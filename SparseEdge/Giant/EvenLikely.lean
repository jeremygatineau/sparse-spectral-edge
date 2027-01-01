module

public import SparseEdge.Giant.Even
public import SparseEdge.Giant.OuterFacts
public import SparseEdge.Giant.Width

@[expose] public section


/-! # The extension from a random block

Let O be the outer set of the random graph and K a set disjoint from O that depends only on the edges which do not end in O.
Given these edges and the graph inside O, the edges from the complement of O to O are fresh. So `gram_operator` and the second
moment of WZS1 hold for the blocks of the random graph (`fresh_likely`). With the bounds for the diagonal of the resolvent
(`Width`), for the constant direction (`Constant`) and for S (`OuterFacts`) the assumptions of `even_of` hold with high
probability, so the extension multiplies the norm of all approximate null vectors by √(p/(1-p)) up to a factor 1+o(1)
(`even_likely`). -/
open Finset Matrix Real MeasureTheory Filter Topology
open scoped NNReal ComplexConjugate
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Green.Micro
variable {n : ℕ} {d p : ℝ} {z : ℕ → ℂ} {W S : Matrix (Fin n) (Fin n) ℂ}

/-- Every power of log n is smaller than every power of n. -/
lemma log_power (C : ℝ) (k : ℕ) {ε ϑ : ℝ} (hε : 0 < ε) (hϑ : 0 < ϑ) : ∀ᶠ n : ℕ in atTop, C*log n^k*(n:ℝ)^(-ε) ≤ ϑ := by
  have t := ((isLittleO_log_rpow_rpow_atTop k hε).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at t
  filter_upwards [t.eventually_le_const hϑ] with n h
  rw [rpow_neg n.cast_nonneg]
  simpa [div_eq_mul_inv, mul_assoc] using h

/-- The estimates for the fresh block with the projection W and the inverse S. -/
def Fresh (d θ : ℝ) (W S : Matrix (Fin n) (Fin n) ℂ) (A : Sample n) : Prop :=
  (∀ y, |‖lift (W*noise d.toNNReal (edgeProb d.toNNReal n) A*S)ᴴ y‖^2-
    bitVar d.toNNReal (edgeProb d.toNNReal n)*frob S*‖lift Wᴴ y‖^2| ≤ θ*‖y‖^2) ∧
      ‖lift (W*noise d.toNNReal (edgeProb d.toNNReal n) A*S) constant‖ ≤ √n*θ

/-- The conditions on W and S. -/
structure Ready (d γ C : ℝ) (W S : Matrix (Fin n) (Fin n) ℂ) : Prop where
  norm : ∀ u, ‖lift Wᴴ u‖ ≤ ‖u‖
  col : ∀ j, colSq W j ≤ (n:ℝ)^(-γ)
  sparse : Sparse (C*log n) S
  frob : bitVar d.toNNReal (edgeProb d.toNNReal n)*frob S ≤ C

/-- **The estimates for fixed blocks.** -/
lemma fresh_fixed {γ C θ : ℝ} (hd : 1 < d) (hγ : 0 < γ) (hC : 0 < C) (hθ : 0 < θ) : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, 0 ≤ t n ∧ ∀ W S : Matrix (Fin n) (Fin n) ℂ, Ready d γ C W S →
      (bernoulliMatrix n (edgeProb d.toNNReal n)).real {A | ¬Fresh d θ W S A} ≤ t n := by
  have d0 : 0 < d := by linarith
  obtain ⟨t, ht, h⟩ := gram_operator hd hγ hC hθ
  have u : Tendsto (fun n : ℕ => C^4/θ^2*log n^4*(n:ℝ)^(-γ)) atTop (𝓝 0) := by
    have t := ((isLittleO_log_rpow_rpow_atTop (4:ℕ) hγ).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (C^4/θ^2)
    rw [mul_zero] at t
    refine t.congr fun n => ?_
    rw [rpow_neg n.cast_nonneg]
    simp [div_eq_mul_inv, mul_assoc]
  refine ⟨fun n => |t n|+C^4/θ^2*log n^4*(n:ℝ)^(-γ), by simpa using ht.abs.add u, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop d] with n h hn dn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨by positivity, fun W S r => ?_⟩
  set q := edgeProb d.toNNReal n
  have v1 : bitVar d.toNNReal q ≤ (n:ℝ)⁻¹ := by
    have q0 := q.2.1
    rw [bitVar, Real.coe_toNNReal d d0.le]
    calc (q:ℝ)*(1-q)/d ≤ q*1/d := by gcongr; linarith
      _ = _ := by rw [edgeProb_eq d0 dn]; field_simp
  have L0 : 0 ≤ C*log n := mul_nonneg hC.le (log_natCast_nonneg n)
  have F : frob W ≤ n*(n:ℝ)^(-γ) := by
    rw [frob_col]; refine (sum_le_sum fun i _ => r.col i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have R : ∑ i, ‖∑ j, S i j‖^2 ≤ n*(C*log n)^4 := by
    refine (sum_le_sum fun i _ => (?_ : _ ≤ (C*log n)^4)).trans_eq (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
    have : ‖∑ j, S i j‖ ≤ C*log n*(C*log n) := by
      rw [← sum_filter_ne_zero]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => r.sparse.entry i j).trans ?_)
      rw [sum_const, nsmul_eq_mul]; gcongr; exact r.sparse.row i
    exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (by ring)
  have second : (bernoulliMatrix n q).real {A | ¬‖lift (W*noise d.toNNReal q A*S) constant‖^2 ≤ n*θ^2} ≤
      C^4/θ^2*log n^4*(n:ℝ)^(-γ) := by
    refine (markov (fun A => sq_nonneg _) (by positivity)).trans ?_
    have e : ∫ A, ‖lift (W*noise d.toNNReal q A*S) constant‖^2 ∂bernoulliMatrix n q =
        bitVar d.toNNReal q*(frob W*∑ i, ‖∑ j, S i j‖^2) := by
      rw [← apply_second]
      refine congrArg _ (funext fun A => ?_)
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun g _ => ?_
      congr 2
      have : (fun i => ∑ j, S i j) = S *ᵥ fun _ => 1 := by ext i; simp [mulVec, dotProduct]
      rw [this, mulVec_mulVec, mulVec_mulVec]; rfl
    have := frob_nonneg W
    rw [e, div_le_iff₀ (by positivity)]
    calc _ ≤ (n:ℝ)⁻¹*(n*(n:ℝ)^(-γ)*(n*(C*log n)^4)) := by gcongr
      _ = _ := by field_simp
  refine (measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((h W S r.norm r.col r.sparse r.frob).trans (le_abs_self _)) second))
  by_contra c
  rw [Set.mem_union, not_or] at c
  refine hA ⟨not_not.1 c.1, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, sq_sqrt n0.le]; exact not_not.1 c.2

variable {J : ∀ n, Finset (Fin n) → Sample n → Finset (Fin n)} (cong : ∀ n O A B, Agree O A B → J n O A = J n O B)
  (dis : ∀ n O A, Disjoint (J n O A) O)
include cong dis

/-- **The estimates for the random blocks.** -/
theorem fresh_likely (hd : 1 < d) (h : Root d p) (z : ℕ → ℂ) {γ C θ : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hθ : 0 < θ)
    {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, 0 < b n) : ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w →
      Ready d γ C (smooth (b x.1) (J x.1 O x.2) (shifted d (z x.1) x.2)) (outer O d (z x.1) x.2) →
      Fresh d θ (smooth (b x.1) (J x.1 O x.2) (shifted d (z x.1) x.2)) (outer O d (z x.1) x.2) x.2 := by
  obtain ⟨t, ht, h'⟩ := fresh_fixed hd hγ hC hθ
  refine outer_likely (R := fun n O A => Ready d γ C (smooth (b n) (J n O A) (shifted d (z n) A)) (outer O d (z n) A) →
    Fresh d θ (smooth (b n) (J n O A) (shifted d (z n) A)) (outer O d (z n) A) A) hd h ht one_pos ?_
  filter_upwards [h', hb] with n ⟨t0, h'⟩ b0 O _ A w _
  -- the entries from the complement of O to O are fresh
  refine mix_le (fun i j => decide (i ∉ O)) fun B => ?_
  set W := smooth (b n) (J n O A) (shifted d (z n) A)
  set S := outer O d (z n) B
  have eJ (C) : J n O (mix (into O) A (mix (fun i j => decide (i ∉ O)) B C)) = J n O A :=
    (cong n O _ _ (agree_mix O A _)).symm
  have eK (C) : smooth (b n) (J n O A) (shifted d (z n) (mix (into O) A (mix (fun i j => decide (i ∉ O)) B C))) = W :=
    smooth_congr fun i _ j hj => by
      have : j ∉ O := fun c => disjoint_left.1 (dis n O A) hj c
      simp [shifted, mix, into, this]
  have eS (C) : outer O d (z n) (mix (into O) A (mix (fun i j => decide (i ∉ O)) B C)) = S :=
    block_congr fun i hi j hj => by simp [shifted, mix, into, hi, hj]
  by_cases r : Ready d γ C W S
  · refine (measureReal_mono (fun C hC => ?_) (measure_ne_top _ _)).trans (h' W S r)
    refine fun s => hC ?_
    have eZ : W*noise d.toNNReal (edgeProb d.toNNReal n) C*S =
        W*noise d.toNNReal (edgeProb d.toNNReal n) (mix (into O) A (mix (fun i j => decide (i ∉ O)) B C))*S :=
      sandwich (smooth_right b0) block_left fun i hi j hj => by
        have : i ∉ O := fun c => disjoint_left.1 (dis n O A) hi c
        simp [noise, mix, into, hj, this]
    simp only [eJ, eK, eS]
    unfold Fresh at s ⊢
    rw [← eZ]; exact fun _ => s
  · refine (measureReal_mono (s₂ := ∅) (fun C hC => ?_) (measure_ne_top _ _)).trans (by rwa [measureReal_empty])
    refine (hC ?_).elim
    simp only [eJ, eK, eS]
    exact fun c => (r c).elim

/-- **The extension multiplies all norms by the same factor**, up to a factor 1+o(1), with high probability. -/
theorem even_likely (hd : 1 < d) (h : Root d p) {α : ℝ} (hα : 0 < α) (hz : ∀ᶠ n : ℕ in atTop, |‖z n‖-1| ≤ (n:ℝ)^(-α))
    {β C δ : ℝ} (hβ : 0 < β) (hC : 0 < C) (hδ : 0 < δ) : ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w →
      Cut (shifted d (z x.1) x.2) (outer O d (z x.1) x.2) (J x.1 O x.2) O (C*log x.1) →
      Even (shifted d (z x.1) x.2) (outer O d (z x.1) x.2) (J x.1 O x.2) (p/(1-p)) δ ((x.1:ℝ)^(-β)) := by
  have d0 : 0 < d := by linarith
  have p1 : 0 < 1-p := sub_pos.2 h.lt_one
  have lim : Tendsto (fun n => ‖z n‖) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) hz
      ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop)
  set τ := p/(1-p)
  have τ0 : 0 ≤ τ := div_nonneg h.pos.le p1.le
  -- the width b = n^(-γ)
  obtain ⟨γ, γ0, g1, g2, g3⟩ : ∃ γ, 0 < γ ∧ γ ≤ 1/24 ∧ γ ≤ α ∧ γ ≤ β/2 :=
    ⟨min (1/24) (min α (β/2)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨θ, θ0, θ1, θδ⟩ : ∃ θ, 0 < θ ∧ θ ≤ 1/2 ∧ 10*(1+τ)*θ ≤ δ := by
    refine ⟨min (1/2) (δ/(10*(1+τ))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 10*(1+τ)*(δ/(10*(1+τ))) := by gcongr; exact min_le_right _ _
      _ = δ := by field_simp
  obtain ⟨C₁, C₁0, facts⟩ := outer_facts hd h lim
  -- the column sums are bounded up to a small probability
  refine eventually_of_prob fun η hη => ?_
  obtain ⟨K, K0, hK⟩ := outer_columns hd h lim hη
  refine ⟨fun x => ∀ O w, Split x.2 O w → ∑ j, ‖∑ i, outer O d (z x.1) x.2 i j‖^2 ≤ K*x.1, hK, ?_⟩
  set D := √(d*K)
  have D0 : 0 ≤ D := sqrt_nonneg _
  obtain ⟨ϑ, ϑ0, ϑθ, small⟩ : ∃ ϑ, 0 < ϑ ∧ ϑ ≤ θ ∧ 3*D*((4+τ+D)*ϑ) ≤ θ := by
    refine ⟨min θ (θ/(3*D*(4+τ+D)+1)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 3*D*((4+τ+D)*(θ/(3*D*(4+τ+D)+1))) := by gcongr; exact min_le_right _ _
      _ = θ*(3*D*(4+τ+D)/(3*D*(4+τ+D)+1)) := by ring
      _ ≤ _ := mul_le_of_le_one_right θ0.le ((div_le_one (by positivity)).2 (by linarith))
  have C₂0 : 0 < max C₁ (τ+θ) := lt_max_of_lt_left C₁0
  have γ2 : 0 < γ/2 := by positivity
  have fresh := fresh_likely (p := p) cong dis hd h z γ2 C₂0 ϑ0 (b := fun n : ℕ => (n:ℝ)^(-γ))
    (by filter_upwards [eventually_gt_atTop 0] with n hn; positivity)
  have diag := eventually_flip (diagonal_small (z := fun n => conj (z n)) hd γ0 g1 g2 (by simpa using hz))
  have pow (C : ℝ) (k : ℕ) {ε ϑ : ℝ} (hε : 0 < ε) (hϑ : 0 < ϑ) :=
    tendsto_index (P := fun n => bernoulliMatrix n (edgeProb d.toNNReal n)).eventually (log_power C k hε hϑ)
  filter_upwards [facts θ θ0, fresh, diag, constant_dual hd lim ϑ0, tendsto_index.eventually (eventually_gt_atTop 0),
    tendsto_index.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop d), pow (1+C^4) 4 γ2 one_pos,
    pow (C*C) 2 (show 0 < β/2 by positivity) θ0, pow 1 1 hβ ϑ0,
    tendsto_index.eventually ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)]
    with ⟨n, A⟩ facts fresh diag dual hn dn l1 l2 l3 L1 cols O w s c
  dsimp only [Function.comp] at *
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have b0 : 0 < (n:ℝ)^(-γ) := by positivity
  obtain ⟨tr, total, sparse⟩ := facts O w s
  set N := shifted d (z n) A with hN
  set S := outer O d (z n) A
  set q := edgeProb d.toNNReal n with hq
  set l := log n
  have mono {ε ε' : ℝ} (h : ε ≤ ε') : (n:ℝ)^(-ε') ≤ (n:ℝ)^(-ε) := rpow_le_rpow_of_exponent_le n1 (by linarith)
  have L2 : 1 ≤ l^2 := one_le_pow₀ L1
  have ready : Ready d (γ/2) (max C₁ (τ+θ)) (smooth ((n:ℝ)^(-γ)) (J n O A) N) S := by
    refine ⟨fun u => by rw [smooth_star b0]; exact smooth_norm b0 u, fun j => ?_, ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, ?_⟩
    · refine (smooth_col b0 c (by rw [hN, ← shifted_adj]; exact diag) j).trans ?_
      have e : (n:ℝ)^(-γ) = (n:ℝ)^(-(γ/2))*(n:ℝ)^(-(γ/2)) := by rw [← rpow_add n0]; congr 1; ring
      calc _ ≤ (n:ℝ)^(-γ)*((1+C^4)*l^4) := by
            gcongr
            have : 1 ≤ l^4 := one_le_pow₀ L1
            nlinarith [show 0 ≤ C^4 by positivity]
        _ = (1+C^4)*l^4*(n:ℝ)^(-(γ/2))*(n:ℝ)^(-(γ/2)) := by rw [e]; ring
        _ ≤ 1*(n:ℝ)^(-(γ/2)) := by gcongr
        _ = _ := one_mul _
    · exact (sparse.entry i j).trans (by gcongr; exact le_max_left _ _)
    · exact (sparse.row i).trans (by gcongr; exact le_max_left _ _)
    · exact (sparse.col j).trans (by gcongr; exact le_max_left _ _)
    · exact (by linarith [(abs_le.1 tr).2] : _ ≤ τ+θ).trans (le_max_right _ _)
  obtain ⟨gram, row⟩ := fresh O w s ready
  have ab : (n:ℝ)^(-β)/(n:ℝ)^(-γ) ≤ (n:ℝ)^(-(β/2)) := by
    rw [← rpow_sub n0]; exact rpow_le_rpow_of_exponent_le n1 (by linarith)
  have E : Even N S (J n O A) τ (10*(1+τ)*θ) ((n:ℝ)^(-β)) := by
    refine even_of (Z := noise d.toNNReal q A) (μ := ((q/√d : ℝ) : ℂ)) (v := bitVar d.toNNReal q*frob S) (D := D) (ϑ := ϑ)
      (ℓ := l) c b0 θ0 θ1 τ0 (fun y => (gram y).trans (by gcongr)) tr D0 ϑ0.le (by linarith) (by positivity) hn
      (fun i hi j hj => ?_) dual total row ?_ small ?_ ?_
    · have ne : i ≠ j := by rintro rfl; exact disjoint_left.1 c.dis hi hj
      simp only [hN, shifted, noise, ones, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_one, ite_eq_right ne,
        sub_zero, centerBit, Real.coe_toNNReal d d0.le]
      rw [← Complex.ofReal_add]; congr 1; ring
    · have e : ‖lift Sᴴ constant‖^2 ≤ K*n := by
        refine le_trans (le_of_eq ?_) (cols O w s)
        rw [norm_lift]
        refine sum_congr rfl fun j _ => ?_
        rw [← norm_star (∑ i, _), star_sum]; congr 2
        exact sum_congr rfl fun i _ => by simp [constant]; rfl
      refine le_of_sq_le_sq ?_ D0
      have qe : (q:ℝ) = d/n := edgeProb_eq d0 dn
      rw [mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_sqrt n0.le, sq_sqrt (by positivity), div_pow,
        sq_sqrt d0.le, qe]
      calc _ ≤ (d/n)^2/d*n*(K*n) := by gcongr
        _ = _ := by field_simp
    · simpa using l3
    · calc _ ≤ C*l*(C*l)*(n:ℝ)^(-(β/2)) := by gcongr
        _ = C*C*l^2*(n:ℝ)^(-(β/2)) := by ring
        _ ≤ _ := l2
  exact fun y yK ya => (E y yK ya).trans (by gcongr)

end SparseEdge.Giant
