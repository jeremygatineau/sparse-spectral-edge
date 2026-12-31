module

public import SparseEdge.Balance.Budgets
public import SparseEdge.Balance.Identity
public import SparseEdge.Balance.Score
public import SparseEdge.Rows.DirectionRate

@[expose] public section


/-! # The balance of the tilted matrix at the scales of the process law

The last step of the balance argument. At one vertex:

* `Inputs.bounds` collects all facts which enter the abstract balance. They are the relations of the deletion, the
  bounds below the cutoff, and the moments;
* `rare` and `mean_charge` derive the two `Inputs` from the diagonal bound for sparse matrices and from the
  direction estimate. Both lose a subpolynomial factor only (`eventually_inputs`).

The time is n^θ with θ ≤ 1/8, and the slack M = n^ζ with a small ζ > 0 is larger than every such factor. So
`certificate` applies and gives `statistic_balance_at`: the tilted matrices satisfy the refined identity together with
every symmetric statistic that has a bounded increment and a pairing with the traces. The score is such a statistic.
This is the main result `sparse_balance_at`: given the entrance event, the tilted matrices satisfy `Sparse` with the
errors n^(65ζ-θ) and n^(13ζ). `statistic_balance` and `sparse_balance` are the case θ = 1/16 at the scales of
`Balance/Scales`, with the errors `fine` and `crude`. -/
noncomputable section
open MeasureTheory Matrix Finset Real Filter
open scoped NNReal
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose SingularValues Green Green.Micro Replace.Direction Resolvent
open Balance.Site.Data (listDeg listDeg_nonneg)
variable {Γ : Type*} [Fintype Γ] {n : ℕ} {S : Site Γ n}

/-- **All facts which enter the balance.** -/
theorem Inputs.bounds (H : S.Inputs) : Bounds S.law S.vertex (fun α => S.z α.1) wd (fun α => S.o α.1) aux prim
    S.T S.ν (S.M^4) S.d := by
  classical
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  obtain ⟨-, -, m1, m2, m3⟩ := S.M_large
  have t := S.Tp
  have M1 : 1 ≤ S.M := by linarith
  have M0 : 0 < S.M := by linarith
  have up : S.M ≤ S.M^4 := le_self_pow₀ M1 (by decide)
  have up2 : (S.M*S.ν)^2 ≤ (S.M^4)^2*S.ν^2 := by rw [mul_pow]; gcongr
  have card : (0:ℝ) ≤ Fintype.card (Idx Γ) := by positivity
  have good (w) (g : S.vertex.g w = 1) := S.good_of_gate g
  have capped (w) (h : S.vertex.s w = 1) : ∀ α k, S.diag α w k ≤ S.M*S.ν := by
    by_contra q
    exact zero_ne_one ((ite_eq_right q).symm.trans h)
  have form (α) : S.η α+S.M*(S.M*S.ν) ≤ S.M^4*S.ν := by
    have w1 : 2*(S.T*S.ν^3) ≤ S.M^4*S.ν/2 := by scale
    have w2 : S.M*(S.M*S.ν) ≤ S.M^4*S.ν/2 := by scale
    linarith [(S.η_bounds α).2.2]
  have cap0 : 0 ≤ S.M*S.ν := by positivity
  refine
    { H.moments with
      large := by scale
      pos := p
      small := by scale
      one := M1.trans up
      fine := by scale
      hd := S.deg
      hc := m1.trans up
      card := by linarith
      off := fun α => (S.off α.1).trans up
      width := fun α => ⟨(width α).1, (wd_bound α).2⟩
      shift := fun α => S.shift α.1
      full_trace := fun α w => S.tr_eq α w
      minor_trace := fun α w => S.tr_eq α (cutBits 0 w)
      near := fun α w => S.near w α
      g01 := fun w => (ite_eq_or_eq _ _ _).symm
      s01 := fun w => (ite_eq_or_eq _ _ _).symm
      big := fun w g => (good w g).1.1
      goodA := fun w g α => ⟨S.form_nonneg _, ((S.form_le (good w g).1.2.1 α _).1.trans ?_).trans (form α)⟩
      goodC := fun w g α => ⟨S.form_nonneg _, ((S.form_le (good w g).1.2.1 α _).2.trans ?_).trans (form α)⟩
      goodB := fun w g α => ⟨(S.big_tr (good w g).1.1 α).1, (S.big_tr (good w g).1.1 α).2.trans (by scale)⟩
      goodΘ := fun w α => (S.count w α).1
      goodS := H.step
      goodΔ := fun w g α β => ?_
      fullX := fun w h α => ⟨S.diag_nonneg α w (.inl 0), (capped w h α 0).trans (by gcongr)⟩
      fullΔ := fun w h α β => ?_
      root := fun w α => S.root w α
      incr := fun w α => S.incr w α
      exch := fun F α => S.exch α F
      exch₂ := fun F α β => S.exch₂ α β F
      trans := fun w g h α β => (S.trans w α β (fun α k => (good w g).1.2.1 α (.inl k)) (capped w h)).trans (by scale) }
  · gcongr; exact (S.short_le (good w g).2.2).1
  · gcongr; exact (S.short_le (good w g).2.1).1
  · obtain ⟨a, b⟩ := S.overlap_le (Nat.le_succ n) (fun α k => (good w g).1.2.1 α (.inl k)) α β
    exact (abs_of_nonneg a).trans_le (b.trans up2)
  · obtain ⟨a, b⟩ := S.overlap_le le_rfl (capped w h) α β
    exact (abs_of_nonneg a).trans_le (b.trans up2)

/-! ### The two estimates which depend on the law -/

/-- Both matrices are exploration matrices with a bounded shift of the mean. -/
lemma Q_explore : ∃ τ : ℂ, ‖τ‖ ≤ √S.d ∧ ∀ {m : ℕ} (α : Idx Γ) (b : Sample m),
    S.Q α b = exploreShift S.d (size n) (S.z α.1) τ b := by
  have s := (size_pos n).ne'
  have rd := sqrt_pos.2 S.dp
  have e : S.μ = S.d/√S.d/size n := by rw [μ, div_sqrt, S.size_inv]; field_simp
  refine ⟨(((S.d-size n*S.p.val)/√S.d : ℝ) : ℂ), ?_, fun α b => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.2 S.mean_le.1) rd.le),
      div_le_iff₀ rd, mul_self_sqrt S.dp.le]
    exact sub_le_self _ (mul_nonneg (size_pos n).le S.p.2.1)
  ext j k : 1
  simp only [Q, Deletion.bitMatrix, exploreShift, shifted, of_apply, val, centerBit, e]
  rw [← Complex.ofReal_div, sub_add_eq_add_sub, ← Complex.ofReal_add]
  congr 2
  field_simp
  ring

/-- **High diagonals are rare.** This applies to the minor and to the full matrix. -/
lemma rare {m : ℕ} {c : ℝ} (c0 : 0 ≤ c) (c1 : 12*c ≤ S.M) (c2 : Fintype.card (Idx Γ)*(2*c) ≤ S.M)
    (prob : ∀ α : Idx Γ, (bernoulliMatrix m S.p).real {b | ∃ k, c*((1+reg (S.η α) (S.Q α b))/(size n*S.η α)+S.η α) <
      (res (S.η α) (S.Q α b) k k).im} ≤ 2*c/size n) :
    (bernoulliMatrix m S.p).real {b | Big S.T (S.pt b) ∧ ¬S.Cap b} ≤ S.M*S.ν^4 := by
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  refine (measureReal_mono (s₂ := ⋃ α, _) ?_).trans ((measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum fun α _ => prob α).trans ?_))
  · rintro b ⟨big, bad⟩
    simp only [Cap, Low, not_forall, not_le] at bad
    obtain ⟨α, k, hk⟩ := bad
    refine Set.mem_iUnion.2 ⟨α, k, lt_of_le_of_lt ?_ hk⟩
    have w : 1/(size n*S.η α) ≤ S.ν := by
      have h := (S.η_bounds α).2.1
      have := S.Tp
      calc _ ≤ 1/(size n*(S.T*S.ν^3/2)) := by
            have := size_pos n; have := S.νp; gcongr
        _ ≤ _ := by rw [S.size_inv]; scale
    have w' : S.η α ≤ S.ν := (S.η_bounds α).2.2.trans (by scale)
    calc c*((1+reg (S.η α) (S.Q α b))/(size n*S.η α)+S.η α) = c*(1/(size n*S.η α)+S.tr α b+S.η α) := by
          rw [tr, add_div]
      _ ≤ c*(S.ν+10*S.ν+S.ν) := by gcongr; exact (S.big_tr big α).2
      _ = 12*c*S.ν := by ring
      _ ≤ _ := by gcongr
  · rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, S.size_inv, div_div_eq_mul_div, div_one]
    gcongr

/-- **The mean of the charge** from the bound for the constant direction. -/
lemma mean_charge (hn : 0 < n) {C : ℝ} (hC : 242*S.d*C ≤ S.M)
    (a : ∀ α : Idx Γ, S.ν*(∫ w, gammaTest (S.η α) (√(wd α)*S.T) (√n)⁻¹ (S.Q α (cutBits 0 w)) ∂S.law) ≤
      C/(√(wd α)*S.T)) (α : Idx Γ) :
    ∫ b, {b | S.Good b}.indicator (S.charge α) b ∂S.minorLaw ≤ S.M*(S.ν^3/S.T) := by
  have p := S.νp; have t := S.Tp; have dp := S.dp
  let g (b : Sample n) := gammaTest (S.η α) (√(wd α)*S.T) (√n)⁻¹ (S.Q α b)
  have g0 (b) : 0 ≤ g b := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
    (add_nonneg (S.line_le α b Sum.inl_injective).1 (S.line_le α b Sum.inr_injective).1))
  have k0 : 0 < √(wd α) := sqrt_pos.2 (wd_bound α).1
  have pt (b : Sample n) : {b | S.Good b}.indicator (S.charge α) b ≤ 121*S.d*S.ν^4*g b := by
    by_cases h : S.Good b
    swap
    · rw [Set.indicator_of_notMem (by exact h)]; have := g0 b; positivity
    rw [Set.indicator_of_mem (by exact h)]
    have e : reg (S.η α) (S.Q α b)/(√(wd α)*S.T) = S.tr α b/S.ν := by
      rw [tr, S.size_inv, η]; field_simp
    have w₁ : 1 ≤ 121*(1+S.tr α b/S.ν)⁻¹^2 := by
      obtain ⟨b0, b1⟩ := S.big_tr h.1 α
      have : S.tr α b/S.ν ≤ 10 := (div_le_iff₀ p).2 b1
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith [show 0 ≤ S.tr α b/S.ν by positivity]
    have w₂ : S.ν^4 ≤ (√n)⁻¹^2 := by
      have np : 0 < (n:ℝ) := by exact_mod_cast hn
      rw [inv_pow, sq_sqrt np.le, ← one_div, le_div_iff₀ np, ← S.size_eq, mul_comm]
      gcongr
      exact le_size n
    have l := add_nonneg (S.line_le α b Sum.inl_injective).1 (S.line_le α b Sum.inr_injective).1
    change _ ≤ 121*S.d*S.ν^4*((1+reg (S.η α) (S.Q α b)/(√(wd α)*S.T))⁻¹^2*
      ((√n)⁻¹^2*(S.line α b Sum.inl+S.line α b Sum.inr)))
    rw [e, charge, μ_sq]
    calc _ = S.d*S.ν^4*(1*(S.ν^4*(S.line α b Sum.inl+S.line α b Sum.inr))) := by ring
      _ ≤ S.d*S.ν^4*((121*(1+S.tr α b/S.ν)⁻¹^2)*((√n)⁻¹^2*(S.line α b Sum.inl+S.line α b Sum.inr))) := by gcongr
      _ = _ := by ring
  have a := a α
  rw [S.split fun b _ _ => g b] at a
  simp only [FiniteMean.const] at a
  integrate pt
  have G0 : 0 ≤ ∫ b, g b ∂S.minorLaw := integral_nonneg g0
  have k1 : S.T/2 ≤ √(wd α)*S.T := by linarith [mul_le_mul_of_nonneg_right (width α).2.1 t.le]
  rw [le_div_iff₀ (by positivity)] at a
  have := (mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ S.ν*∫ b, g b ∂S.minorLaw)).trans a
  rw [← mul_div_assoc, le_div_iff₀ t]
  calc _ = 242*S.d*(S.ν*(∫ b, g b ∂S.minorLaw)*(S.T/2))*S.ν^3 := by ring
    _ ≤ 242*S.d*C*S.ν^3 := by gcongr
    _ ≤ _ := by gcongr

/-- **The inputs hold** if the slack exceeds a subpolynomial function, which depends on d only. -/
theorem eventually_inputs {d : ℝ≥0} (hd : 1 < (d:ℝ)) : ∃ f : ℕ → ℝ, Subpower f ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Site Γ n,
    S.d = d → S.ν = size n^(-(1/4):ℝ) → (∀ r, ‖S.z r-unitDir (S.z r)‖ ≤ S.ν) → f (n+1) ≤ S.M →
    (∀ w, S.vertex.g w = 1 → |S.stat w-S.stat (cutBits 0 w)| ≤ S.M^4*S.ν^2) → S.Inputs := by
  obtain ⟨c, hc, diag⟩ := adaptive_diagonals hd (√d) (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨C, hC, dir⟩ := tilted_rate hd (by norm_num : (0:ℝ) < 1/4) one_pos
  let I : ℝ := Fintype.card (Idx Γ)
  refine ⟨fun n => (12+2*I)*c n+(1+(242*d*C n)^2),
    ((sp_const _).mul hc).add ((sp_const 1).add (((sp_const _).mul hC).pow 2)), ?_⟩
  have sub := tendsto_add_atTop_nat 1
  filter_upwards [sub.eventually diag, sub.eventually dir, eventually_gt_atTop 0]
    with n ⟨c0, diag⟩ dir hn S hS hν near room step
  subst hS
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp
  have cI : 0 ≤ I*c (n+1) := mul_nonneg (Nat.cast_nonneg _) c0
  have near (α : Idx Γ) : ‖S.z α.1-unitDir (S.z α.1)‖ ≤ 1/size n^(1/4:ℝ) := by
    rw [one_div, ← rpow_neg (size_pos n).le, ← hν]; exact near _
  obtain ⟨τ, hτ, e⟩ := S.Q_explore
  have rare {m : ℕ} (hm : m ≤ n+1) : (bernoulliMatrix m S.p).real {b | Big S.T (S.pt b) ∧ ¬S.Cap b} ≤ S.M*S.ν^4 := by
    refine S.rare c0 ?_ ?_ fun α => ?_
    · nlinarith [sq_nonneg (242*S.d*C (n+1))]
    · nlinarith [sq_nonneg (242*S.d*C (n+1))]
    · simp only [e]
      exact diag m hm S.p S.mean_le.1 (S.z α.1) _ _ (unit_dir _) (near α) hτ (S.η α) (S.ηp α)
  refine ⟨rare n.le_succ, rare le_rfl, S.mean_charge hn (C := C (n+1)) ?_ fun α => ?_, step⟩
  · nlinarith [sq_nonneg (242*S.d*C (n+1)-1)]
  have k : 1 ≤ √(wd α)*S.T ∧ √(wd α)*S.T*S.ν ≤ 1 := by
    obtain ⟨-, h₁, h₂⟩ := width α
    have : 2*S.T*S.ν ≤ 1 := by scale
    exact ⟨le_trans (by scale : 1 ≤ 1/2*S.T) (by gcongr), le_trans (by gcongr) this⟩
  have := (dir n le_rfl ⟨(0 : Fin (n+1)).succAbove, Fin.succAbove_right_injective⟩ (fun _ => S.T) t.le (S.z α.1) _
    (unit_dir _) (near α) (√(wd α)*S.T) k.1 (by have := k.2; rwa [hν] at this)).constant
  have e (w : Sample (n+1)) : S.Q α (cutBits 0 w) =
      (tiltedQ S.d S.T (S.z α.1) w).submatrix (0 : Fin (n+1)).succAbove (0 : Fin (n+1)).succAbove := by
    rw [← S.Q_eq]; exact (Deletion.bitMatrix_delete _ _ _ _).symm
  simp only [e, η]
  rw [hν]
  exact this

end SparseEdge.MicroLaw.Balance.Site

namespace SparseEdge.MicroLaw.Closing
open Drift Signed Balance Green Green.Micro Replace.Direction
open Balance.Site.Data (degree_cap)
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

/-- **The balance at the time n^θ for a statistic**, with the slack n^ζ. At size n the statistic is `H n`, also for the
minor. The slack may be taken above any subpolynomial function q. The two errors are n^(65ζ-θ) and n^(13ζ). -/
theorem statistic_balance_at {θ ζ : ℝ} (ζ0 : 0 < ζ) (ζθ : 18*ζ ≤ θ) (θ8 : θ ≤ 1/8) {e D : ℕ → ℝ}
    (he : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(65*ζ-θ) ≤ e n) (hD : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(13*ζ) ≤ D n)
    {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ}
    (ho : ∀ r n, |o r n| ≤ O) (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n)
    (H : ℕ → ∀ {m : ℕ}, Sample m → ℝ)
    (symm : ∀ n {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Sample m),
      H n (SingularValues.relabel σ b) = H n b)
    {ρ : ℝ} {q : ℕ → ℝ} (hq : Subpower q)
    (pair : ∀ (n : ℕ) (S : Site Γ n), S.d = d → S.T = power θ (n+1) → S.l = (steps (n+1):ℝ)^2 → q (n+1) ≤ S.M →
      (∀ {m : ℕ} (b : Sample m), S.stat b = H (n+1) b) →
      (∀ w, S.vertex.g w = 1 → |S.stat w-S.stat (cutBits 0 w)| ≤ S.M^4*S.ν^2) ∧
      (S.Inputs → Paired S.law S.vertex S.T S.ν (S.M^4) ρ)) :
    ∀ᶠ n in atTop, ∃ Om, Identity (tiltedLaw d (power θ) n) (fun A => ((sampleAt d (power θ) scale z n A).1, H n A)) wd
      (fun α => o α.1 n) prim (power θ n) (d/(d-1)) (1/(d-1)) ρ (e n) (D n) Om := by
  obtain ⟨f, hf, inputs⟩ := Site.eventually_inputs (Γ := Γ) hd
  obtain ⟨K, K1, cert⟩ := certificate (Idx Γ)
  let I : ℝ := Fintype.card (Idx Γ)
  -- one slack for all losses
  have room := (((sp_const (10^6*(d+d/(d-1)+I)+|O|+1+K+|ρ|)).add
    ((((sp_steps.pow 2).add (sp_const (2*d))).pow 2).add (hf.pow 2))).add (hq.pow 2)).eventually_le
      ζ0
  apply ev_succ
  have sub := tendsto_add_atTop_nat 1
  filter_upwards [inputs, sub.eventually room, sub.eventually (degree_cap d 16), sub.eventually rad,
    sub.eventually (radial_near ho rad), sub.eventually he, sub.eventually hD] with n inputs room tail rad near he hD
  have N1 : 1 ≤ size n := by unfold size; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have np := size_pos n
  have time : power θ (n+1) = size n^θ := power_eq (by linarith) n.succ_pos
  have up {a b : ℝ} (h : a ≤ b) : size n^a ≤ size n^b := rpow_le_rpow_of_exponent_le N1 h
  change _+(_+f (n+1)^2)+q (n+1)^2 ≤ size n^ζ at room
  have G0 : 0 ≤ 10^6*((d:ℝ)+d/(d-1)+I) := by
    have : 0 ≤ (d:ℝ)/(d-1) := div_nonneg d.2 (by linarith)
    positivity
  have G1 : 1 ≤ 10^6*((d:ℝ)+d/(d-1)+I) := by
    have : 0 ≤ (d:ℝ)/(d-1) := div_nonneg d.2 (by linarith)
    have : (0:ℝ) ≤ I := Nat.cast_nonneg _
    linarith
  have l0 := sq_nonneg ((steps (n+1):ℝ)^2+2*d)
  have f0 := sq_nonneg (f (n+1))
  have q0 := sq_nonneg (q (n+1))
  have O0 := abs_nonneg O
  have ρ0 := abs_nonneg ρ
  let S : Site Γ n :=
    { d := d
      T := power θ (n+1)
      ν := size n^(-(1/4):ℝ)
      M := size n^ζ
      l := (steps (n+1):ℝ)^2
      z := fun r => z r (n+1)
      o := fun r => o r (n+1)
      stat := H (n+1)
      symm := symm (n+1)
      deg := hd
      νp := by positivity
      size_eq := by scale
      room := by
        rw [time, ← rpow_mul_natCast np.le]; exact up (by push_cast; linarith)
      small := by
        rw [time, ← rpow_mul_natCast np.le, ← rpow_add np]
        exact (up (by push_cast; linarith)).trans_eq (rpow_zero _)
      slack := by linarith
      off := fun r => by linarith [ho r (n+1), le_abs_self O]
      shift := fun r => by rw [rad, offset_scale]; rfl
      tail := tail }
  obtain ⟨step, pair⟩ := pair n S rfl rfl rfl (by change _ ≤ size n^ζ; nlinarith [sq_nonneg (q (n+1)-1)])
    fun _ => rfl
  have i := inputs S rfl rfl near (by change _ ≤ size n^ζ; nlinarith [sq_nonneg (f (n+1)-1)]) step
  have m := S.M_large.1
  change 10^6 ≤ size n^ζ at m
  have hρ : |ρ| ≤ S.M^4 := by
    refine le_trans (by linarith : |ρ| ≤ size n^ζ) (le_self_pow₀ (by linarith) (by decide))
  have vertex : S.vertex.x = fun A => ((sampleAt d (power θ) scale z (n+1) A).1, H (n+1) A) :=
    funext fun w => Prod.ext (funext fun α => by
      change matrixTest (S.Q α w) (S.ν^3) S.T (wd α) = matrixTest (tiltedQ d S.T (S.z α.1) w) (scale (n+1)) S.T (wd α)
      rw [S.Q_eq, show scale (n+1) = S.ν^3 from ite_eq_right n.succ_ne_zero]) rfl
  refine ⟨_, vertex ▸ cert i.bounds hρ (pair i) ?_ ?_⟩
  · change size n^(65*ζ-θ) ≤ e (n+1) at he
    refine le_trans ?_ he
    change K*((size n^ζ)^4)^16/power θ (n+1) ≤ _
    have k : K ≤ size n^ζ := by linarith
    rw [time, rpow_sub np, show 65*ζ = ζ*(65:ℕ) by push_cast; ring, rpow_mul_natCast np.le]
    gcongr
    calc _ = K*(size n^ζ)^64 := by ring
      _ ≤ size n^ζ*(size n^ζ)^64 := by gcongr
      _ = _ := by ring
  · change size n^(13*ζ) ≤ D (n+1) at hD
    refine le_trans ?_ hD
    change 8*((size n^ζ)^4)^3 ≤ _
    rw [show 13*ζ = ζ*(13:ℕ) by push_cast; ring, rpow_mul_natCast np.le]
    calc _ = 8*(size n^ζ)^12 := by ring
      _ ≤ size n^ζ*(size n^ζ)^12 := by gcongr; linarith
      _ = _ := by ring

/-- **The balance at the closing scales for a statistic**, at the time n^(1/16). -/
theorem statistic_balance {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ}
    (ho : ∀ r n, |o r n| ≤ O) (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n)
    (H : ℕ → ∀ {m : ℕ}, Sample m → ℝ)
    (symm : ∀ n {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Sample m),
      H n (SingularValues.relabel σ b) = H n b)
    {ρ : ℝ} {q : ℕ → ℝ} (hq : Subpower q)
    (pair : ∀ (n : ℕ) (S : Site Γ n), S.d = d → S.T = time (n+1) → S.l = (steps (n+1):ℝ)^2 → q (n+1) ≤ S.M →
      (∀ {m : ℕ} (b : Sample m), S.stat b = H (n+1) b) →
      (∀ w, S.vertex.g w = 1 → |S.stat w-S.stat (cutBits 0 w)| ≤ S.M^4*S.ν^2) ∧
      (S.Inputs → Paired S.law S.vertex S.T S.ν (S.M^4) ρ)) :
    ∀ᶠ n in atTop, ∃ Om, Identity (tiltedLaw d time n) (fun A => ((sampleAt d time scale z n A).1, H n A)) wd
      (fun α => o α.1 n) prim (time n) (d/(d-1)) (1/(d-1)) ρ (fine n) (crude n) Om := by
  have pos : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop 1
  refine statistic_balance_at (θ := 1/16) (ζ := 1/2048) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hd ho rad H symm
    hq pair
  · filter_upwards [pos] with n h; unfold fine cap; scale [h]
  · filter_upwards [pos] with n h; unfold crude cap; scale [h]

/-- **The balance at the time n^θ.** The statistic is the score. -/
theorem sparse_balance_at {θ ζ : ℝ} (ζ0 : 0 < ζ) (ζθ : 18*ζ ≤ θ) (θ8 : θ ≤ 1/8) {e D : ℕ → ℝ}
    (he : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(65*ζ-θ) ≤ e n ∧ e n ≤ 1) (hD : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(13*ζ) ≤ D n)
    {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ} (ho : ∀ r n, |o r n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n)
    (inner : ∀ᶠ n in atTop, (tiltedLaw d (power θ) n).real {w | ¬Inner d (power θ) scale z n w} ≤ e n) :
    ∀ᶠ n in atTop, Sparse d (power θ) scale z o e D n := by
  have b := statistic_balance_at ζ0 ζθ θ8 (he.mono fun _ h => h.1) hD hd ho rad
    (fun n {m} b => Site.scoreStat d (tilt d (power θ n) n) n b)
    (fun n {m} σ b => Site.scoreStat_relabel _ _ _ σ b) (ρ := 1/√d) (sp_const 1) fun n S hd ht _ _ hS => by
      have hS {m : ℕ} (b : Sample m) : S.stat b = Site.scoreStat S.d S.p (n+1) b := by
        rw [hS, Site.p, hd, ht]
      exact ⟨S.score_step hS, fun i => hd ▸ S.score_paired hS i⟩
  filter_upwards [b, inner, he, hD, eventually_gt_atTop 0] with n b inner he hD hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨⟨le_trans (by positivity) he.1, he.2⟩, (one_le_rpow n1 (by linarith)).trans hD, inner, b⟩

/-- **The balance at the closing scales**, at the time n^(1/16). -/
theorem sparse_balance {d : ℝ≥0} (hd : 1 < (d:ℝ)) {z : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ} {O : ℝ} (ho : ∀ r n, |o r n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ r, ‖z r n‖^2 = 1+o r n/√n)
    (inner : ∀ᶠ n in atTop, (tiltedLaw d time n).real {w | ¬Inner d time scale z n w} ≤ fine n) :
    ∀ᶠ n in atTop, Sparse d time scale z o fine crude n := by
  have pos : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop 1
  refine sparse_balance_at (θ := 1/16) (ζ := 1/2048) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hd ho rad inner
  · filter_upwards [pos] with n h; unfold fine cap; and_intros <;> scale [h]
  · filter_upwards [pos] with n h; unfold crude cap; scale [h]

end SparseEdge.MicroLaw.Closing
