module

public import SparseEdge.Walks.PathTransfer

@[expose] public section


/-! # The reverse comparison for the auxiliary trace labels

The lower member of a pair can use the upper member to bound its
logarithmic derivative. For the same Schur parameter as in the vertex
identity, compare its half-width defect with the defect of the upper
member, using the common positive spectral weights. This adds no new
trace coordinates to the cutoff. -/
noncomputable section
open MeasureTheory Finset Real Matrix
open scoped NNReal ComplexConjugate
namespace SparseEdge.MicroLaw.Balance.Site
open Drift Signed Signed.NoisyClose Green Green.Micro Resolvent

private lemma scalar_reverse (v : ℝ) {u : ℝ} (hu : 0 < u) :
    √2*(u/√2/(v^2+(u/√2)^2))-u/(v^2+u^2) ≤
      2*(√2*(u/(v^2+u^2))-√2*u/(v^2+(√2*u)^2)) := by
  have a : √2*(u/√2/(v^2+(u/√2)^2))-u/(v^2+u^2) =
      u^3/((2*v^2+u^2)*(v^2+u^2)) := by
    rw [div_pow,sq_sqrt zero_le_two]; field_simp; ring
  have b : √2*(u/(v^2+u^2))-√2*u/(v^2+(√2*u)^2) =
      √2*u^3/((v^2+u^2)*(v^2+2*u^2)) := by
    rw [mul_pow,sq_sqrt zero_le_two]; field_simp; ring
  rw [a,b,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have e : v^2+2*u^2 ≤ 2*√2*(2*v^2+u^2) := by
    have p : 1 ≤ √2 := one_le_sqrt.mpr (by norm_num)
    nlinarith [sq_nonneg v,mul_le_mul_of_nonneg_right p (show 0 ≤ 2*v^2+u^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ u^3*(v^2+u^2) by positivity)]

private lemma form_reverse {n : ℕ} {H : Matrix (Copy n) (Copy n) ℂ} (h : H.IsHermitian)
    (f : Bool → ℝ) (y : Fin n → Bool) (a : Fin n → Copy n) {u : ℝ} (hu : 0 < u) :
    let A := fun t => Deletion.form f t (imagBlock H t a) y
    √2*A (u/√2)-A u ≤ 2*(√2*A u-A (√2*u)) := by
  intro A
  let b (i : Fin n) := f (y i)
  obtain ⟨w,w0,g⟩ := form_spectral h (spread a b)
  have e t (ht : 0 < t) : A t = t + ∑ i, w i*(t/(h.eigenvalues i^2+t^2)) := by
    rw [← (g t ht).1,spread_form]; rfl
  rw [e _ (by positivity),e u hu,e _ (by positivity),mul_add,mul_div_cancel₀ _ (by positivity : √2 ≠ 0),
    add_sub_add_left_eq_sub,mul_add,add_sub_add_left_eq_sub]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have k := mul_le_mul_of_nonneg_left (scalar_reverse (h.eigenvalues i) hu) (w0 i)
  linarith only [k]

variable {Γ : Type*} [Fintype Γ] {n : ℕ} (S : Site Γ n)

/-- Bound the defect on the lower label by the very same difference
of quadratic forms used on the upper label. -/
lemma reverse_defect (w : Sample (n+1)) {α : Idx Γ} (hα : prim α) :
    |S.vertex.A (aux α) w*S.vertex.C (aux α) w-S.vertex.Θ (aux α) w| ≤
    4*((√2*S.vertex.A (aux α) w-S.vertex.A α w)*S.vertex.C (aux α) w+
      (√2*S.vertex.C (aux α) w-S.vertex.C α w)*S.vertex.A (aux α) w) := by
  have e : √2*S.η (aux α) = S.η α := by
    rw [S.η_aux hα,mul_div_cancel₀ _ (by positivity : √2 ≠ 0)]
  have a := form_reverse (herm_isHermitian (S.Q α (cutBits 0 w))) S.val (out 0 w).2 Sum.inr (S.ηp (aux α))
  have c := form_reverse (herm_isHermitian (S.Q α (cutBits 0 w))) S.val (low 0 w) Sum.inl (S.ηp (aux α))
  dsimp only at a c
  rw [e] at a c
  let A := Deletion.outer S.val (S.z α.1) 0 w
  let C := Deletion.inner S.val (S.z α.1) 0 w
  let u := S.η (aux α)
  have a' : √2*A (u/√2)-S.vertex.A (aux α) w ≤ 2*(√2*S.vertex.A (aux α) w-S.vertex.A α w) := a
  have c' : √2*C (u/√2)-S.vertex.C (aux α) w ≤ 2*(√2*S.vertex.C (aux α) w-S.vertex.C α w) := c
  have a0 : 0 ≤ S.vertex.A (aux α) w := S.form_nonneg _
  have c0 : 0 ≤ S.vertex.C (aux α) w := S.form_nonneg _
  have d : S.vertex.A (aux α) w*S.vertex.C (aux α) w-S.vertex.Θ (aux α) w ≤
      2*((√2*A (u/√2)-S.vertex.A (aux α) w)*S.vertex.C (aux α) w+
        (√2*C (u/√2)-S.vertex.C (aux α) w)*S.vertex.A (aux α) w) :=
    (Deletion.vertex_count S.val (S.z α.1) 0 w (S.ηp (aux α))).choose_spec.2.1
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (S.count w (aux α)).1))]
  linarith only [d,mul_le_mul_of_nonneg_right a' c0,mul_le_mul_of_nonneg_right c' a0]

/-- Average the reverse bound using the primary pair's conditional
mean difference and the lower label's mean size. -/
lemma reverse_half (W : Pt (Idx Γ) → ℝ) (hW : ∀ p, 0 ≤ W p) (α : Idx Γ) (hα : prim α) :
    ∫ w, W (S.vertex.y w)*(S.vertex.g w*|S.vertex.A (aux α) w*S.vertex.C (aux α) w-S.vertex.Θ (aux α) w|) ∂S.law ≤
      S.M^4*(S.ν^2/S.T)*∫ w, W (S.vertex.y w)*
        (S.vertex.g w*(|(S.vertex.y w).1 α|+|(S.vertex.y w).1 (aux α)|)) ∂S.law := by
  classical
  obtain ⟨p, m, d1, dm, r, s⟩ := S.facts
  have t := S.Tp; have dp := S.dp
  let E (b : Sample n) (y : Fin n → Bool) (x : Bool × (Fin n → Bool)) :=
    4*((√2*S.a (aux α) b x.2-S.a α b x.2)*S.c (aux α) b y+(√2*S.c (aux α) b y-S.c α b y)*S.a (aux α) b x.2)
  let one (b : Sample n) : ℝ := if S.Good b then 1 else 0
  let V (b : Sample n) := |(S.pt b).1 α|+|(S.pt b).1 (aux α)|
  have pt (w : Sample (n+1)) : W (S.vertex.y w)*(S.vertex.g w*|S.vertex.A (aux α) w*S.vertex.C (aux α) w-S.vertex.Θ (aux α) w|) ≤
      W (S.pt (cutBits 0 w))*one (cutBits 0 w)*E (cutBits 0 w) (low 0 w) (out 0 w) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (S.reverse_defect w hα) (abs_nonneg _) ?_) (hW _)
    · change S.gate _ _ _ ≤ _
      simp only [one]
      split
      · exact (S.gate_le _ _ _).2.1
      · simp [gate, *]
    · simp only [one]; split <;> norm_num
  refine (FiniteMean.mono pt).trans ?_
  rw [S.split fun b y x => W (S.pt b)*one b*E b y x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (S.split fun b y x => W (S.pt b)*(S.gate b y x*V b)).ge (by positivity))
  rw [← integral_const_mul]
  refine FiniteMean.mono fun b => ?_
  simp only [integral_const_mul, integral_mul_const]
  by_cases h : S.Good b
  swap
  · simp [one, h, gate]
  -- the mean of the defect, and the mass of the cutoff
  have G : 1/2 ≤ ∫ y, ∫ x, S.gate b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p := by
    have a := S.gate_mean h (φ := fun _ _ => 1) fun _ _ => by
      rw [abs_one]; nlinarith [one_le_pow₀ (n := 9) (by linarith [S.size_large] : 1 ≤ size n)]
    simp only [mul_one, FiniteMean.const] at a
    have : S.ν^16 ≤ 1/2 := by scale
    linarith [(abs_le.1 a).1]
  have mE : ∫ y, ∫ x, E b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p ≤ 400*(S.d*(S.ν^2/S.T))*V b := by
    obtain ⟨⟨-, -, -, a0, a1⟩, ⟨-, -, -, c0, c1⟩⟩ := S.mean_near h (aux α)
    obtain ⟨ha, hc⟩ := S.mean_half hα b
    have e : ∫ y, ∫ x, E b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p =
        4*((√2*(∫ y, S.a (aux α) b y ∂bitLaw (Fin n) S.p)-∫ y, S.a α b y ∂bitLaw (Fin n) S.p)*
            (∫ y, S.c (aux α) b y ∂bitLaw (Fin n) S.p)+
          (√2*(∫ y, S.c (aux α) b y ∂bitLaw (Fin n) S.p)-∫ y, S.c α b y ∂bitLaw (Fin n) S.p)*
            (∫ y, S.a (aux α) b y ∂bitLaw (Fin n) S.p)) := by
      simp only [E]
      mean_simp [S.fresh_snd]
    have tr : √2*S.tr (aux α) b-S.tr α b ≤ 2*(S.ν/S.T)*V b := by
      have k : √2*√(wd (aux α)) = √(wd α) := by
        rw [← sqrt_mul zero_le_two]; congr 1; simp [wd, aux, show α.2.2 = false from hα]; ring
      have k2 := (width α).2.2
      have e : √2*S.tr (aux α) b-S.tr α b = √(wd α)*(S.ν/S.T)*((S.pt b).1 (aux α)-(S.pt b).1 α) := by
        rw [S.tr_eq, S.tr_eq, ← k]; unfold rt ratio; field_simp; ring
      have v : (S.pt b).1 (aux α)-(S.pt b).1 α ≤ V b := (le_abs_self _).trans ((abs_sub _ _).trans_eq (add_comm _ _))
      rw [e]
      calc _ ≤ √(wd α)*(S.ν/S.T)*V b := by gcongr
        _ ≤ _ := by gcongr
    have two {u v : ℝ} (hu : u ≤ 2*S.d*(√2*S.tr (aux α) b-S.tr α b)) (v0 : 0 ≤ v) (hv : v ≤ 11*S.ν) :
        u*v ≤ 44*(S.d*(S.ν^2/S.T))*V b := by
      calc u*v ≤ 2*S.d*(2*(S.ν/S.T)*V b)*(11*S.ν) := by
            refine mul_le_mul (hu.trans (by gcongr)) hv v0 (by positivity)
        _ = _ := by ring
    rw [e]
    linarith [two ha c0 c1, two hc a0 a1, show 0 ≤ S.d*(S.ν^2/S.T)*V b by positivity]
  have w : 800*(S.d*(S.ν^2/S.T)) ≤ S.M^4*(S.ν^2/S.T) := by scale
  have V0 : 0 ≤ V b := by positivity
  simp only [one, h, ite_true, mul_one]
  calc _ ≤ W (S.pt b)*(400*(S.d*(S.ν^2/S.T))*V b) := mul_le_mul_of_nonneg_left mE (hW _)
    _ ≤ W (S.pt b)*(S.M^4*(S.ν^2/S.T)*V b*(1/2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hW _); linarith [mul_le_mul_of_nonneg_right w V0]
    _ ≤ W (S.pt b)*(S.M^4*(S.ν^2/S.T)*V b*∫ y, ∫ x, S.gate b y x ∂Green.Micro.fresh n S.p ∂bitLaw (Fin n) S.p) := by
        have := hW (S.pt b); gcongr
    _ = _ := by ring

/-- Each primary index uses its auxiliary index, and conversely. -/
def partner (α : Idx Γ) : Idx Γ := (α.1,α.2.1,!α.2.2)

variable {S}

theorem all_bounds (H : S.Ready) :
    MeanBounds S.law S.vertex (fun α => S.z α.1) wd (fun α => S.o α.1) partner (fun _ => True)
      S.T S.ν (S.M^4) S.d := by
  refine ⟨H.toScales, ⟨H.lost,H.lost',H.ward,H.prod,H.mean,H.indep₁,H.indep₂,H.lin₀,H.lin₁,H.lin₂,?_⟩,
    H.full_trace,H.minor_trace,H.near,H.g01,H.s01,H.big,H.goodA,H.goodC,H.goodB,H.goodΘ,H.stepSq,
    H.goodΔ,H.fullX,H.fullΔ,H.root,H.incr,H.exch,H.exch₂,H.trans⟩
  rintro W hW ⟨r,j,b⟩ _
  cases b
  · exact S.half W hW (r,j,false) rfl
  · exact S.reverse_half W hW (r,j,false) rfl

end SparseEdge.MicroLaw.Balance.Site
