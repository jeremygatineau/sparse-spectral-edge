module

public import SparseEdge.Noise.TraceLaw
public import SparseEdge.TraceLaw

@[expose] public section


/-! # Trace estimates after deleting vertices and adding a rank-one matrix

The smooth count changes by at most one per deleted vertex and one for the
outer product. All estimates keep the normalization of the original matrix.
The range estimate uses the noisy sharp law. At zero intensity both estimates
follow from the Bernoulli trace law alone. -/
noncomputable section
open MeasureTheory Filter Real Finset Matrix
open scoped NNReal
namespace SparseEdge.TraceLaw.Noisy
open MicroLaw Resolvent MicroLaw.Signed MicroLaw.Signed.NoisyClose MicroLaw.Drift Green Green.Micro SingularValues

/-- Project the columns perpendicular to the left factor of the outer product.
The two Gram matrices are positive rank-one updates of the same matrix. -/
theorem reg_outer {ι : Type*} [Fintype ι] [DecidableEq ι] {η : ℝ} (he : 0 < η)
    (A : Matrix ι ι ℂ) (u w : ι → ℂ) : |reg η (A + vecMulVec u w) - reg η A| ≤ 1 := by
  let S := ∑ i, ‖u i‖^2
  by_cases zero : S = 0
  · have hu : u = 0 := by
      funext i
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖u j‖)).1 zero i (mem_univ _)
      simpa using this
    simp [hu]
  have nz : (S : ℂ) ≠ 0 := by exact_mod_cast zero
  have norm : ∑ i, star (u i)*u i = (S : ℂ) := star_dotProduct_self u
  let v j := (∑ i, star (u i)*A i j)/(S : ℂ)
  let H := A - vecMulVec u v
  have h (j) : ∑ i, star (u i)*H i j = 0 := by
    simp only [H, Matrix.sub_apply, vecMulVec_apply, mul_sub, sum_sub_distrib, ← mul_assoc,
      ← sum_mul, norm, v, mul_div_cancel₀ _ nz, sub_self]
  have step (b : ι → ℂ) : (H + vecMulVec u b)ᴴ * (H + vecMulVec u b) =
      Hᴴ*H + vecMulVec (fun i => (√S : ℂ)*star (b i)) (star fun i => (√S : ℂ)*star (b i)) := by
    ext a c
    have l : ∑ i, star (H i a)*u i = 0 := by
      simpa [star_sum, star_mul] using congrArg star (h a)
    have s : (√S : ℂ)^2 = S := by exact_mod_cast sq_sqrt (show 0 ≤ S by unfold S; positivity)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.add_apply, vecMulVec_apply, star_add, star_mul,
      add_mul, mul_add, sum_add_distrib, Pi.star_apply, star_star]
    simp_rw [← mul_assoc (star (H _ a)) (u _) (b c), mul_assoc (star (b a)) (star (u _)) (H _ c),
      mul_assoc (star (b a)) (star (u _)) (u _ * b c), ← mul_assoc (star (u _)) (u _) (b c)]
    rw [← sum_mul, l, ← mul_sum, h, ← mul_sum, ← sum_mul, norm]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← s]; ring
  have a := reg_rank_one he (step (v+w))
  have b := reg_rank_one he (step v)
  rw [show H + vecMulVec u (v+w) = A + vecMulVec u w by ext; simp [H,vecMulVec_apply,mul_add]; ring] at a
  rw [show H + vecMulVec u v = A by simp [H]] at b
  exact abs_sub_le_iff.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

/-- The event includes every principal minor of codimension at most L and
every complex outer product on that minor, simultaneously. -/
def Bad {n : ℕ} (L : ℕ) (η ε M : ℝ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : Prop :=
  ∃ l m : ℕ, l ≤ L ∧ ∃ (e : Fin l ⊕ Fin m ≃ Fin (n+1)) (u v : Fin m → ℂ),
    ε*M < |reg η (toBlocks₂₂ (A.submatrix e e) + vecMulVec u v)-M|

/-- The case with no deletion, including the original matrix when u = 0. -/
lemma Bad.full {n L : ℕ} {η ε M : ℝ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ}
    {u v : Fin (n+1) → ℂ} (h : ε*M < |reg η (A + vecMulVec u v)-M|) :
    Bad L η ε M A :=
  ⟨0,n+1,Nat.zero_le _,Equiv.emptySum (Fin 0) (Fin (n+1)),u,v,h⟩

lemma Bad.bound {n L : ℕ} {η ε M : ℝ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ}
    (h : Bad L η ε M A) (he : 0 < η) : ε*M < |reg η A-M| + (L+1 : ℝ) := by
  obtain ⟨l,m,hl,e,u,v,h⟩ := h
  let B := A.submatrix e e
  have b := reg_block_bound he (toBlocks₁₁ B) (toBlocks₁₂ B) (toBlocks₂₁ B) (toBlocks₂₂ B)
  rw [fromBlocks_toBlocks, show reg η B = reg η A from reg_submatrix _ _ _, Fintype.card_fin, abs_sub_comm] at b
  have a := reg_outer he (toBlocks₂₂ B) u v
  have c : (l:ℝ) ≤ L := by exact_mod_cast hl
  linarith [abs_sub_le (reg η (toBlocks₂₂ B + vecMulVec u v)) (reg η (toBlocks₂₂ B)) M,
    abs_sub_le (reg η (toBlocks₂₂ B)) (reg η A) M]

variable {d : ℝ≥0} {O : ℝ}

/-- Evaluate the cubic at the proposed scale m. The residual controls the
relative error with denominator r, even if the drift is negative. -/
lemma residual {η w r m δ : ℝ} (hd : 1 < (d:ℝ)) (he : 0 < η) (hm : 0 < m)
    (root : Root d η w r) (small : |coeff d*m^3+w*m-η| ≤ δ*η) : |r-m| ≤ δ*r := by
  have c := one_le_coeff hd
  have rp := root.1
  have id : (r-m)*(η+coeff d*m*r*(r+m)) = -(coeff d*m^3+w*m-η)*r := by
    linear_combination m*root.2
  apply le_of_mul_le_mul_right _ he
  calc
    _ ≤ |r-m| *(η+coeff d*m*r*(r+m)) := by gcongr; exact le_add_of_nonneg_right (by positivity)
    _ = |coeff d*m^3+w*m-η| *r := by
      rw [← abs_of_pos (by positivity : 0 < η+coeff d*m*r*(r+m)), ← abs_mul, id,
        abs_mul, abs_neg, abs_of_pos rp]
    _ ≤ δ*η*r := by gcongr
    _ = _ := by ring

lemma Bad.far {n L : ℕ} {η ε δ r m : ℝ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ}
    (h : Bad L η ε (size n*η*m) A) (he : 0 < η) (hr : 0 < r) (hm : 0 < m)
    (hδ : 0 < δ) (tol : 8*δ ≤ ε) (near : |r-m| ≤ δ*r) (twice : r ≤ 2*m)
    (large : (L+1:ℝ) ≤ ε/2*(size n*η*m)) :
    δ < |normTrace (size n) η A/r-1| := by
  have np := size_pos n
  have mass : 0 < size n*η*r := by positivity
  by_contra! close
  rw [normTrace, div_div, div_sub_one mass.ne', abs_div, abs_of_pos mass, div_le_iff₀ mass] at close
  have M := h.bound he
  have b : |size n*η*r-size n*η*m| ≤ size n*η*(δ*r) := by
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < size n*η)]
    gcongr
  have c : δ*(size n*η*r) ≤ ε/4*(size n*η*m) := by
    calc _ ≤ δ*(size n*η*(2*m)) := by gcongr
      _ = (8*δ)/4*(size n*η*m) := by ring
      _ ≤ _ := by gcongr
  linarith [abs_sub_le (reg η A) (size n*η*r) (size n*η*m)]

/-- The law on the product space at zero noise. -/
lemma zero_law (hd : 1 < (d:ℝ)) (O : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z → ∀ F : Noise,
    ∀ η, size n^(-(3/4):ℝ) ≤ η → η ≤ size n^(-(1/24):ℝ) →
    ∀ r, -η^(2/3:ℝ) ≤ drift n d s z 0 → Root d η (drift n d s z 0) r →
      (law n d s F).real {x | ε < |trace d s z F 0 η x/r-1|} ≤ C/(size n*η*r)+size n^(-(3/4):ℝ) := by
  obtain ⟨C,C0,H⟩ := TraceLaw.trace_law hd O hε
  refine ⟨C,C0,?_⟩
  filter_upwards [H] with n H s z W F η lo hi r low root
  simp only [drift,zero_div,sub_zero] at low root
  let S := {A : Sample (n+1) | ε < |TraceLaw.trace d s z η A/r-1|}
  have e : {x : Sample (n+1) × Gauss (n+1) F | ε < |trace d s z F 0 η x/r-1|} =
      S ×ˢ Set.univ := by
    ext x
    simp [S,trace,Q,Drift.perturb,TraceLaw.trace]
  rw [e,law,measureReal_def,Measure.prod_prod,measure_univ,mul_one]
  exact H s z W η ⟨lo,hi⟩ r low root


/-- A common statement for the Gaussian comparison and its noise-free special case. -/
def Range (d : ℝ≥0) (O : ℝ) (allow : ℝ → Prop) (L : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    ∀ (F : Noise) (σ : ℝ), σ ∈ Set.Icc 0 (size n^(1/8:ℝ)) → allow σ →
    ∀ η ∈ Set.Icc (size n^(-(9/20):ℝ)) (size n^(-(1/24):ℝ)),
    (law n d s F).real {x | Bad L η ε (size n*η*(η/coeff d)^(1/3:ℝ)) (Q d s z F σ x)} ≤
      C/(size n*η^(4/3:ℝ))+size n^(-(3/4):ℝ)

set_option maxHeartbeats 450000 in
private lemma range_aux (hd : 1 < (d:ℝ)) {allow : ℝ → Prop} (L : ℕ) {ε : ℝ} (hε : 0 < ε)
    (input : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
      ∀ (F : Noise) (σ : ℝ), σ ∈ Set.Icc 0 (size n^(1/8:ℝ)) → allow σ →
      ∀ η, size n^(-(3/4):ℝ) ≤ η → η ≤ size n^(-(1/24):ℝ) →
      ∀ r, -η^(2/3:ℝ) ≤ drift n d s z σ → Root d η (drift n d s z σ) r →
        (law n d s F).real {x | δ < |trace d s z F σ η x/r-1|} ≤ C/(size n*η*r)+size n^(-(3/4):ℝ)) :
    Range d O allow L ε := by
  let δ := min (1/2) (ε/8)
  have dp : 0 < δ := by unfold δ; positivity
  have d1 : δ ≤ 1/2 := min_le_left _ _
  have tol : 8*δ ≤ ε := by linarith [show δ ≤ ε/8 from min_le_right _ _]
  obtain ⟨C,C0,H⟩ := input δ dp
  have cp := zero_lt_one.trans_le (one_le_coeff hd)
  refine ⟨2*coeff d*C,by positivity,?_⟩
  filter_upwards [H, drift_le hd O, size_large (by norm_num : (0:ℝ) < 3/40) (4/δ),
    size_large (by norm_num : (0:ℝ) < 2/5) (((L:ℝ)+1)/(ε/2)*coeff d^(1/3:ℝ))]
    with n H dr big mass s z W F σ hσ ok η hη
  have np := size_pos n
  have n1 := one_le_size n
  have ep := (rpow_pos_of_pos np _).trans_le hη.1
  let m := (η/coeff d)^(1/3:ℝ)
  have mp : 0 < m := by unfold m; positivity
  have large : (L+1:ℝ) ≤ ε/2*(size n*η*m) := by
    rw [mul_comm (ε/2), ← div_le_iff₀ (half_pos hε)]
    unfold m
    rw [Real.div_rpow ep.le cp.le, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine mass.trans ?_
    calc _ = size n*size n^(-(9/20):ℝ)*(size n^(-(9/20):ℝ))^(1/3:ℝ) := by scale []
         _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hη.1 np.le)
           (rpow_le_rpow (by positivity) hη.1 (by norm_num)) (by positivity) (by positivity)
  have hw : |drift n d s z σ| ≤ δ*η^(2/3:ℝ) := by
    have lo := hη.1
    refine (dr s z W σ hσ).trans ?_
    scale [big,lo]
  have hw1 := hw.trans (mul_le_of_le_one_left (by positivity) (by linarith : δ ≤ 1))
  obtain ⟨r,root⟩ := root_exists hd ep (drift n d s z σ)
  have rp := root.1
  have near : |r-m| ≤ δ*r := by
    apply residual hd ep mp root
    have cube : coeff d*m^3 = η := by
      unfold m
      rw [← rpow_mul_natCast (by positivity)]; norm_num; field_simp
    rw [cube,add_comm,add_sub_cancel_right,abs_mul,abs_of_pos mp]
    have mt : m ≤ η^(1/3:ℝ) := rpow_le_rpow (by positivity) (div_le_self ep.le (one_le_coeff hd)) (by norm_num)
    calc _ ≤ δ*η^(2/3:ℝ)*η^(1/3:ℝ) := by gcongr
      _ = _ := by scale []
  have twice : r ≤ 2*m := by nlinarith [(abs_le.1 near).2]
  have lo : size n^(-(3/4):ℝ) ≤ η := (rpow_le_rpow_of_exponent_le n1 (by norm_num)).trans hη.1
  refine (measureReal_mono fun x hx => Bad.far hx ep rp mp dp tol near twice large).trans
    ((H s z W F σ hσ ok η lo hη.2 r (neg_le_of_abs_le hw1) root).trans (add_le_add ?_ le_rfl))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have low := root_low hd ep root hw1
  calc _ = C*(size n*η*η^(1/3:ℝ)) := by rw [show η^(4/3:ℝ) = η*η^(1/3:ℝ) by scale []]; ring
    _ ≤ C*(size n*η*(2*coeff d*r)) := by gcongr
    _ = _ := by ring

/-- Uniform over the field, tilt, noise intensity, shift and width. -/
theorem trace_range (hd : 1 < (d:ℝ)) (O : ℝ) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Range d O (fun _ => True) L ε := by
  apply range_aux hd L hε
  intro δ hδ
  obtain ⟨C,C0,H⟩ := trace_law hd O δ hδ
  refine ⟨C,C0,?_⟩
  filter_upwards [H] with n H s z W F σ hσ _
  exact H s z W F σ hσ

/-- The zero-intensity range estimate needs only the Bernoulli trace law. -/
theorem trace_range_zero (hd : 1 < (d:ℝ)) (O : ℝ) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Range d O (fun σ => σ = 0) L ε := by
  apply range_aux hd L hε
  intro δ hδ
  obtain ⟨C,C0,H⟩ := zero_law hd O hδ
  refine ⟨C,C0,?_⟩
  filter_upwards [H] with n H s z W F σ _ h
  subst σ
  exact H s z W F


/-- The zero-noise bound on the original sample space, with no auxiliary Gaussian. -/
theorem trace_range_bits (hd : 1 < (d:ℝ)) (O : ℝ) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    ∀ η ∈ Set.Icc (size n^(-(9/20):ℝ)) (size n^(-(1/24):ℝ)),
    (fullLaw n d s).real {A | Bad L η ε (size n*η*(η/coeff d)^(1/3:ℝ))
      (core d (tilt d s (n+1)) z A)} ≤ C/(size n*η^(4/3:ℝ))+size n^(-(3/4):ℝ) := by
  obtain ⟨C,C0,H⟩ := trace_range_zero hd O L hε
  refine ⟨C,C0,?_⟩
  filter_upwards [H] with n H s z W η hη
  have np := size_pos n
  have h := H s z W realNoise 0 ⟨le_rfl,by positivity⟩ rfl η hη
  let M := size n*η*(η/coeff d)^(1/3:ℝ)
  have e : {x : Sample (n+1) × Gauss (n+1) realNoise | Bad L η ε M (Q d s z realNoise 0 x)} =
      {A : Sample (n+1) | Bad L η ε M (core d (tilt d s (n+1)) z A)} ×ˢ Set.univ := by
    ext x
    simp [Q,Drift.perturb]
  rw [e,law,measureReal_def,Measure.prod_prod,measure_univ,mul_one] at h
  exact h

set_option maxHeartbeats 450000 in
/-- At tilt t above a fixed threshold, the count is k t up to relative error
ε outside an event of probability at most C/t. No Gaussian noise is needed. -/
theorem trace_entrance (hd : 1 < (d:ℝ)) (O : ℝ) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ t z, B ≤ t → Window n O t z → ∀ k ∈ Set.Icc (1/2:ℝ) 3, let η := √k*t*size n^(-(3/4):ℝ)
      (fullLaw n d t).real {A | Bad L η ε (k*t) (core d (tilt d t (n+1)) z A)} ≤ C/t := by
  let δ := min (1/2) (ε/8)
  have dp : 0 < δ := by unfold δ; positivity
  have d1 : δ ≤ 1/2 := min_le_left _ _
  have tol : 8*δ ≤ ε := by linarith [show δ ≤ ε/8 from min_le_right _ _]
  obtain ⟨C,C0,H⟩ := TraceLaw.trace_law hd O dp
  have cp := zero_lt_one.trans_le (one_le_coeff hd)
  refine ⟨max 2 (max (4*((L:ℝ)+1)/ε) ((3*coeff d+2*O+2)/δ)),3*C+1,by positivity,by positivity,?_⟩
  filter_upwards [H,drift_tilt hd O] with n H dr t z ht W k ⟨k1,k3⟩
  intro η
  obtain ⟨b1,b2,b3⟩ : 2 ≤ t ∧ 4*((L:ℝ)+1)/ε ≤ t ∧ (3*coeff d+2*O+2)/δ ≤ t := by
    simpa only [max_le_iff] using ht
  rw [div_le_iff₀ hε] at b2
  rw [div_le_iff₀ dp] at b3
  have np := size_pos n
  have st := W.tilt.2
  have approx := dr t z W
  have kp : 0 < k := by linarith
  have tp : 0 < t := by linarith
  have ep : 0 < η := by positivity
  obtain ⟨r,root⟩ := root_exists hd ep (TraceLaw.drift n d t z)
  have rp := root.1
  have pos : 0 < TraceLaw.drift n d t z :=
    pos_of_mul_pos_left (by nlinarith [(abs_le.1 approx).1] : 0 < _*√(size n)) (sqrt_nonneg _)
  let m := √k*size n^(-(1/4):ℝ)
  have mp : 0 < m := by unfold m; positivity
  have mass : size n*η*m = k*t := by
    rw [show size n*η*m = √k^2*t*(size n*size n^(-(3/4):ℝ)*size n^(-(1/4):ℝ)) by unfold m; ring,
      sq_sqrt kp.le, show size n*size n^(-(3/4):ℝ)*size n^(-(1/4):ℝ) = 1 by scale [],mul_one]
  have near : |r-m| ≤ δ*r := by
    apply residual hd ep mp root
    let a := √k*size n^(-(3/4):ℝ)
    have ap : 0 < a := by unfold a; positivity
    have cube : m^3 = k*a := by
      unfold m a
      rw [mul_pow, pow_succ, sq_sqrt kp.le,
        show (size n^(-(1/4):ℝ))^3 = size n^(-(3/4):ℝ) by scale []]; ring
    have lin : m = √(size n)*a := by unfold m a; scale []
    have eq : η = t*a := by unfold a; ring
    rw [cube,lin,eq,show coeff d*(k*a)+TraceLaw.drift n d t z*(√(size n)*a)-t*a =
      (coeff d*k+(TraceLaw.drift n d t z*√(size n)-t))*a by ring,abs_mul,abs_of_pos ap,← mul_assoc δ t a]
    apply mul_le_mul_of_nonneg_right _ ap.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (mul_pos cp kp)]
    nlinarith
  have twice : r ≤ 2*m := by nlinarith [(abs_le.1 near).2]
  have low : t/3 ≤ size n*η*r := by
    have : 2*m ≤ 3*r := by nlinarith [(abs_le.1 near).1]
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ size n*η)]
  have large : (L+1:ℝ) ≤ ε/2*(size n*η*m) := by
    rw [mass]
    nlinarith [mul_le_mul_of_nonneg_right k1 (show 0 ≤ t*ε by positivity)]
  have width : η ∈ Set.Icc (size n^(-(3/4):ℝ)) (size n^(-(1/24):ℝ)) := by
    have s1 : 1/2 ≤ √k := (le_sqrt (by norm_num) kp.le).2 (by linarith)
    have s2 : √k ≤ 2 := (sqrt_le_left (by norm_num)).2 (by linarith)
    have n2 : 2 ≤ size n^(1/8:ℝ) := b1.trans st
    refine ⟨le_mul_of_one_le_left (by positivity) (by nlinarith),?_⟩
    calc η ≤ size n^(1/8:ℝ)*size n^(1/8:ℝ)*size n^(-(3/4):ℝ) := by change √k*t*_ ≤ _; gcongr; linarith
      _ = size n^(-(1/2):ℝ) := by scale []
      _ ≤ _ := rpow_le_rpow_of_exponent_le (one_le_size n) (by norm_num)
  rw [← mass]
  refine (measureReal_mono fun x hx => Bad.far hx ep rp mp dp tol near twice large).trans
    ((H t z W η width r (by linarith [rpow_nonneg ep.le (2/3:ℝ)]) root).trans ?_)
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_left C0 (by linarith) low).trans_eq (by field_simp)) ?_
  rw [le_div_iff₀ tp]
  calc _ ≤ size n^(-(3/4):ℝ)*size n^(1/8:ℝ) := by gcongr
    _ = size n^(-(5/8):ℝ) := by scale []
    _ ≤ 1 := rpow_le_one_of_one_le_of_nonpos (one_le_size n) (by norm_num)

/-- The same finite-rank comparison applies throughout the sharp law's
width range, including when the predicted count is bounded. -/
theorem sharp_minors (hd : 1 < (d:ℝ)) (O : ℝ) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s z, Window n O s z →
    ∀ (F : Noise) (σ : ℝ), σ ∈ Set.Icc 0 (size n^(1/8:ℝ)) →
    ∀ η, size n^(-(3/4):ℝ) ≤ η → η ≤ size n^(-(1/24):ℝ) →
    ∀ r, -η^(2/3:ℝ) ≤ drift n d s z σ → Root d η (drift n d s z σ) r →
      (law n d s F).real {x | Bad L η ε (size n*η*r) (Q d s z F σ x)} ≤
        C/(size n*η*r)+size n^(-(3/4):ℝ) := by
  obtain ⟨C,C0,H⟩ := trace_law hd O (ε/8) (by positivity)
  refine ⟨C+((L:ℝ)+1)/(ε/2),by positivity,?_⟩
  filter_upwards [H] with n H s z W F σ hσ η lo hi r low root
  have np := size_pos n
  have ep := (rpow_pos_of_pos np _).trans_le lo
  have rp := root.1
  by_cases big : (L+1:ℝ) ≤ ε/2*(size n*η*r)
  · refine (measureReal_mono fun x hx => Bad.far hx ep rp rp (by positivity : 0 < ε/8)
      (by linarith) (by rw [sub_self,abs_zero]; positivity) (by linarith) big).trans
      ((H s z W F σ hσ η lo hi r low root).trans (add_le_add ?_ le_rfl))
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · refine measureReal_le_one.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [one_le_div (by positivity)]
    refine le_add_of_nonneg_of_le C0 ?_
    rw [le_div_iff₀ (half_pos hε)]
    linarith

end SparseEdge.TraceLaw.Noisy
