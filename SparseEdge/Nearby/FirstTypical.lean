module

public import SparseEdge.Nearby.FirstWeight
public import SparseEdge.Process.Traces

@[expose] public section


/-! # The weight of the first moment and its limit

The weight is the product of the cutoffs of the counts at two widths, u = n^(-9/16-α) and u₁ = n^(-1/2+10β), over a grid
of about n^(1/8+2α) shifts w in a square around the disk |w| ≤ ρ (`gridWeight`). By the trace law a count at one shift is
at most five times its prediction n v^(4/3) up to probability C/(n v^(4/3))+n^(-3/4) (`count_tail`). The grid is
smaller than n u^(4/3), so the weight tends to one in probability (`grid_lim`). The grid is so fine that the weight
controls the counts for all |w| ≤ ρ (`grid_control`). -/
open MeasureTheory Matrix Finset Filter Topology Real
open scoped NNReal
noncomputable section
namespace SparseEdge.Nearby.First
open Resolvent SingularValues MicroLaw MicroLaw.Signed MicroLaw.Drift TraceLaw

/-- **The count at one shift** is rarely above five times its prediction. -/
theorem count_tail {d : ℝ} (hd : 1 < d) (O : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ (n:ℝ)^(1/16:ℝ) →
    ∀ z : ℂ, |‖z‖^2-1| ≤ O/√n → ∀ v : ℝ, (n:ℝ)^(-(3/5):ℝ) ≤ v → v ≤ (n:ℝ)^(-(1/24):ℝ) →
      (bernoulliMatrix n (tilt d s n)).real {A | 5*(n*v^(4/3:ℝ)) < reg v (tiltedQ d s z A)} ≤
        C/(n*v^(4/3:ℝ))+(n:ℝ)^(-(3/4):ℝ) := by
  lift d to ℝ≥0 using by linarith
  obtain ⟨C, C0, law⟩ := trace_law hd O (by norm_num : (0:ℝ) < 1/2)
  have c1 := one_le_coeff hd
  refine ⟨2*coeff d*C, by positivity, ev_succ ?_⟩
  filter_upwards [law, drift_le hd O, size_large (show (0:ℝ) < 1/1000 by norm_num) (4*coeff d),
    size_large (show (0:ℝ) < 1/1000 by norm_num) (2*O+2), size_large (show (0:ℝ) < 1/1000 by norm_num) 2]
    with n law dr b1 b2 b3 s s0 s1 z hz v v0 v1
  change s ≤ size n^_ at s1
  change |_| ≤ O/√(size n) at hz
  change size n^_ ≤ v at v0
  change v ≤ size n^_ at v1
  change (fullLaw n d s).real {A | 5*(size n*_) < _} ≤ 2*coeff d*C/(size n*_)+size n^_
  have np := size_pos n
  have n1 := one_le_size n
  have vp : 0 < v := (by positivity : (0:ℝ) < size n^(-(3/5):ℝ)).trans_le v0
  have W : Window n O s z := ⟨⟨s0, s1.trans (by scale [n1])⟩, hz⟩
  have flat : |drift n d s z| ≤ v^(2/3:ℝ) := by
    have : s+2*O+2 ≤ 2*size n^(1/16:ℝ) := by
      have : size n^(1/1000:ℝ) ≤ size n^(1/16:ℝ) := by scale [n1]
      linarith
    refine ((le_div_iff₀ (sqrt_pos.2 np)).2 ((dr s z W).trans this)).trans ?_
    scale [v0, b3, n1]
  obtain ⟨r, root⟩ := root_exists hd vp (drift n d s z)
  have rp := root.1
  have up := root_cube hd vp (neg_le_of_abs_le flat) root
  have low := root_low hd vp root flat
  have big : 4*coeff d ≤ size n*v^(4/3:ℝ) := b1.trans (by scale [v0, n1])
  have mass : size n*v^(4/3:ℝ) ≤ 2*coeff d*(size n*v*r) := by
    calc _ = size n*v*v^(1/3:ℝ) := by scale []
      _ ≤ size n*v*(2*coeff d*r) := by gcongr
      _ = _ := by ring
  have top : size n*v*r ≤ 2*(size n*v^(4/3:ℝ)) := by
    calc _ ≤ size n*v*(2*v^(1/3:ℝ)) := by gcongr
      _ = _ := by scale []
  have mp : 0 < size n*v*r := by positivity
  have two : 2 ≤ size n*v*r := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2*coeff d); linarith
  have bound := law s z W v ⟨v0.trans' (by scale [n1]), v1⟩ r (neg_le_of_abs_le flat) root
  refine (measureReal_mono fun A hA => ?_).trans (bound.trans (add_le_add ?_ le_rfl))
  · by_contra far
    have near := (abs_le.1 (TraceLaw.count_near vp rp far)).2
    have : 1/(size n*v*r) ≤ 1/2 := one_div_le_one_div_of_le two_pos two
    have := (div_le_iff₀ mp).1 (by linarith : reg v (tiltedQ d s z A)/(size n*v*r) ≤ 2)
    have hA : 5*(size n*v^(4/3:ℝ)) < reg v (tiltedQ d s z A) := hA
    have : 0 < size n*v^(4/3:ℝ) := by positivity
    linarith
  · rw [div_le_div_iff₀ mp (by positivity)]
    calc _ ≤ C*(2*coeff d*(size n*v*r)) := by gcongr
      _ = _ := by ring

/-! ### The grid -/

/-- The points of a square grid. -/
def grid (ρ h : ℝ) {m : ℕ} (i : Fin m × Fin m) : ℂ := ⟨-ρ+i.1*h, -ρ+i.2*h⟩

lemma grid_near {ρ h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 2*ρ/h < m) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ∃ i : Fin m × Fin m, ‖w-grid ρ h i‖ ≤ 2*h := by
  have one (t : ℝ) (ht : |t| ≤ ρ) : ∃ i : Fin m, |t-(-ρ+i*h)| ≤ h := by
    have a := abs_le.1 ht
    have q0 : 0 ≤ (t+ρ)/h := div_nonneg (by linarith) hh.le
    have l := Nat.floor_le q0
    have u := Nat.lt_floor_add_one ((t+ρ)/h)
    have le : (t+ρ)/h ≤ 2*ρ/h := by gcongr; linarith
    refine ⟨⟨⌊(t+ρ)/h⌋₊, by exact_mod_cast l.trans_lt (le.trans_lt hm)⟩, ?_⟩
    rw [le_div_iff₀ hh] at l
    rw [div_lt_iff₀ hh] at u
    exact abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩
  obtain ⟨i, hi⟩ := one w.re ((Complex.abs_re_le_norm w).trans hw)
  obtain ⟨j, hj⟩ := one w.im ((Complex.abs_im_le_norm w).trans hw)
  exact ⟨(i, j), (Complex.norm_le_abs_re_add_abs_im _).trans (by simp only [Complex.sub_re, Complex.sub_im, grid]; linarith)⟩

lemma grid_le {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 ≤ h) {m : ℕ} (i : Fin m × Fin m) : ‖grid ρ h i‖ ≤ 2*(ρ+m*h) := by
  have one (i : Fin m) : |-ρ+i*h| ≤ ρ+m*h := by
    have : (i:ℝ) ≤ m := by exact_mod_cast i.2.le
    have : (i:ℝ)*h ≤ m*h := by gcongr
    have : 0 ≤ (i:ℝ)*h := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have := one i.1; have := one i.2
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by simp only [grid]; linarith)

/-! ### The weight -/

/-- The second width u₁ = n^(-1/2+10β). -/
def wide (β : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-(1/2)+10*β)
/-- The spacing of the grid. -/
def mesh (α : ℝ) (n : ℕ) : ℝ := √n*thin α n/8
/-- The number of points of the grid on a side. -/
def side (ρ α : ℝ) (n : ℕ) : ℕ := ⌈2*ρ/mesh α n⌉₊+1
/-- The indices of the factors: a point of the grid and one of the two widths. -/
abbrev Places (ρ α : ℝ) (n : ℕ) := (Fin (side ρ α n) × Fin (side ρ α n)) × Bool
/-- The shift of a factor. -/
def placeShift (z : ℂ) (ρ α : ℝ) (n : ℕ) (i : Places ρ α n) : ℂ := shiftAt z (grid ρ (mesh α n) i.1) n
/-- The width of a factor. -/
def placeWidth (ρ α β : ℝ) (n : ℕ) (i : Places ρ α n) : ℝ := if i.2 then thin α n else wide β n
/-- **The weight of the first moment.** -/
def gridWeight (d : ℝ) (s : ℕ → ℝ) (z : ℂ) (ρ α β : ℝ) (n : ℕ) (A : Sample n) : ℝ :=
  weight d (s n) (placeShift z ρ α n) (placeWidth ρ α β n) (fun i => 5*(n*placeWidth ρ α β n i^(4/3:ℝ))) A

/-- The units in which all sizes are written: x = n^β and g = n^α, with x large. -/
structure Units (α β B : ℝ) (n : ℕ) (x g : ℝ) : Prop where
  ex : x = (n:ℝ)^β
  eg : g = (n:ℝ)^α
  n1 : (1:ℝ) ≤ n
  x1 : 1 ≤ x
  xB : B ≤ x
  xg : x^100 ≤ g
  gn : g^200 ≤ n

lemma units_large {α β : ℝ} (β0 : 0 < β) (hβ : 100*β ≤ α) (hα : 200*α ≤ 1) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, Units α β B n ((n:ℝ)^β) ((n:ℝ)^α) := by
  have t := (tendsto_rpow_atTop β0).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_ge_atTop 1, t.eventually_ge_atTop B, eventually_ge_atTop 1] with n h1 hB n1
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n1
  refine ⟨rfl, rfl, n1, h1, hB, ?_, ?_⟩
  · rw [← rpow_natCast, ← rpow_mul (by positivity)]
    exact rpow_le_rpow_of_exponent_le n1 (by push_cast; linarith)
  · rw [← rpow_natCast, ← rpow_mul (by positivity)]
    exact (rpow_le_rpow_of_exponent_le n1 (by push_cast; linarith)).trans_eq (rpow_one _)

section units
variable {α β B x g : ℝ} {n : ℕ} (U : Units α β B n x g)
include U

lemma Units.np : (0:ℝ) < n := zero_lt_one.trans_le U.n1
lemma Units.xp : 0 < x := zero_lt_one.trans_le U.x1
lemma Units.gp : 0 < g := zero_lt_one.trans_le ((one_le_pow₀ U.x1).trans U.xg)
lemma Units.thin_eq : thin α n = (n:ℝ)^(-(9/16):ℝ)/g := by rw [thin, rpow_sub U.np, U.eg]
lemma Units.wide_eq : wide β n = (n:ℝ)^(-(1/2):ℝ)*x^10 := by
  rw [wide, rpow_add U.np, U.ex, ← rpow_natCast, ← rpow_mul U.np.le]; congr 2; push_cast; ring
lemma Units.mesh_eq : mesh α n = (n:ℝ)^(-(1/16):ℝ)/g/8 := by
  have := U.np; have := U.gp
  rw [mesh, U.thin_eq]; congr 1; scale []
lemma Units.scale_eq : Closing.scale n = (n:ℝ)^(-(3/4):ℝ) := by
  have := U.np
  rw [Closing.scale, ite_eq_right (by rintro rfl; simp at this)]; scale []

lemma Units.width_bounds {ρ : ℝ} (i : Places ρ α n) : thin α n ≤ placeWidth ρ α β n i ∧
    (n:ℝ)^(-(3/5):ℝ) ≤ placeWidth ρ α β n i ∧ placeWidth ρ α β n i ≤ (n:ℝ)^(-(1/24):ℝ) := by
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1
  unfold placeWidth; rw [U.thin_eq, U.wide_eq]
  split_ifs
  · exact ⟨le_rfl, by scale [h1, h2, h3], by scale [h1, h2, h3, h4]⟩
  · exact ⟨by scale [h1, h2, h3, h4], by scale [h1, h2, h3, h4], by scale [h1, h2, h3, h4]⟩

lemma Units.places {ρ : ℝ} (hρ : 0 < ρ) : (Fintype.card (Places ρ α n) : ℝ) ≤ 2*(16*ρ+2)^2*((n:ℝ)^(1/8:ℝ)*g^2) := by
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h4 := U.n1
  have hp : 0 < mesh α n := by rw [U.mesh_eq]; positivity
  have a : (side ρ α n : ℝ) ≤ (16*ρ+2)*((n:ℝ)^(1/16:ℝ)*g) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*ρ/mesh α n)).le
    have e : 2*ρ/mesh α n = 16*ρ*((n:ℝ)^(1/16:ℝ)*g) := by
      rw [U.mesh_eq, rpow_neg np.le]; field_simp; ring
    have : 1 ≤ (n:ℝ)^(1/16:ℝ)*g := by scale [h1, h2, h4]
    have f : (16*ρ+2)*((n:ℝ)^(1/16:ℝ)*g) = 2*ρ/mesh α n+2*((n:ℝ)^(1/16:ℝ)*g) := by rw [e]; ring
    unfold side; push_cast; rw [f]; linarith
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast
  calc _ = 2*(side ρ α n:ℝ)^2 := by ring
    _ ≤ 2*((16*ρ+2)*((n:ℝ)^(1/16:ℝ)*g))^2 := by gcongr
    _ = 2*(16*ρ+2)^2*(((n:ℝ)^(1/16:ℝ)*g)^2) := by ring
    _ = _ := by congr 1; scale []

lemma Units.place_le {ρ : ℝ} (hρ : 0 < ρ) (i : Places ρ α n) : ‖grid ρ (mesh α n) i.1‖ ≤ 6*ρ+4 := by
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h4 := U.n1
  have hp : 0 < mesh α n := by rw [U.mesh_eq]; positivity
  have h8 : mesh α n ≤ 1 := by
    rw [U.mesh_eq]
    have : (n:ℝ)^(-(1/16):ℝ)/g ≤ 1 := by scale [h1, h2, h4]
    linarith
  refine (grid_le hρ.le hp.le i.1).trans ?_
  have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*ρ/mesh α n)).le
  have : (side ρ α n:ℝ)*mesh α n ≤ 2*ρ+2*mesh α n := by
    calc _ ≤ (2*ρ/mesh α n+2)*mesh α n := by gcongr; unfold side; push_cast; linarith
      _ = _ := by field_simp
  linarith
end units

/-- The shifts stay near the unit circle. -/
lemma shift_circle {z w : ℂ} (hz : ‖z‖ = 1) {n : ℕ} (n1 : (1:ℝ) ≤ n) {r : ℝ} (hw : ‖w‖ ≤ r) :
    ‖shiftAt z w n-z‖ ≤ r/√n ∧ |‖shiftAt z w n‖^2-1| ≤ (2*r+r^2)/√n := by
  have r0 := (norm_nonneg _).trans hw
  have sp : 1 ≤ √(n:ℝ) := one_le_sqrt.2 n1
  have a : ‖shiftAt z w n-z‖ ≤ r/√n := by
    rw [shiftAt, add_sub_cancel_left, norm_div, Complex.norm_real, norm_of_nonneg (sqrt_nonneg _)]; gcongr
  refine ⟨a, ?_⟩
  have b : |‖shiftAt z w n‖-1| ≤ r/√n := by rw [← hz]; exact (abs_norm_sub_norm_le _ _).trans a
  have c : r/√n ≤ r := div_le_self r0 sp
  have e : ‖shiftAt z w n‖^2-1 = (‖shiftAt z w n‖-1)*(‖shiftAt z w n‖+1) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖shiftAt z w n‖+1)]
  have : ‖shiftAt z w n‖+1 ≤ 2+r := by linarith [(abs_le.1 b).2]
  calc _ ≤ r/√n*(2+r) := by gcongr
    _ = _ := by ring

/-- **The weight tends to one in probability.** -/
theorem grid_lim {d : ℝ} (hd : 1 < d) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n ∧ s n ≤ Closing.time n) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ = 1)
    {ρ α β : ℝ} (hρ : 0 < ρ) (β0 : 0 < β) (hβ : 100*β ≤ α) (hα : 200*α ≤ 1) :
    Tendsto (fun n => (tiltedLaw d s n).real {A | gridWeight d s (z n) ρ α β n A ≠ 1}) atTop (𝓝 0) := by
  set r := 6*ρ+4
  obtain ⟨C, C0, tail⟩ := count_tail hd (2*r+r^2)
  have lim : Tendsto (fun n : ℕ => 2*(16*ρ+2)^2*(C+1)*((n:ℝ)^β)⁻¹) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_atTop β0).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul
      (2*(16*ρ+2)^2*(C+1))
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ lim
  filter_upwards [tail, units_large β0 hβ hα 1] with n tail U
  set x := (n:ℝ)^β
  set g := (n:ℝ)^α
  have np := U.np; have gp := U.gp; have xp := U.xp
  have h1 := U.x1; have h2 := U.xg; have h3 := U.gn; have h4 := U.n1
  have time : s n ≤ (n:ℝ)^(1/16:ℝ) := (hs n).2.trans (max_le (by scale [h4]) le_rfl)
  have vp (i : Places ρ α n) : 0 < placeWidth ρ α β n i :=
    (by rw [U.thin_eq]; positivity : 0 < thin α n).trans_le (U.width_bounds i).1
  have Mp (i : Places ρ α n) : 0 < 5*(n*placeWidth ρ α β n i^(4/3:ℝ)) := by have := vp i; positivity
  have one (i : Places ρ α n) : (tiltedLaw d s n).real {A | 5*(n*placeWidth ρ α β n i^(4/3:ℝ)) <
      reg (placeWidth ρ α β n i) (tiltedQ d (s n) (placeShift (z n) ρ α n i) A)} ≤ (C+1)*(g^2/(n:ℝ)^(1/4:ℝ)) := by
    obtain ⟨w0, w1, w2⟩ := U.width_bounds i
    refine (tail (s n) (hs n).1 time _ (shift_circle (hz n) h4 (U.place_le hρ i)).2 _ w1 w2).trans ?_
    have up := vp i
    rw [U.thin_eq] at w0
    have a : C/(n*placeWidth ρ α β n i^(4/3:ℝ)) ≤ C*(g^2/(n:ℝ)^(1/4:ℝ)) := by
      rw [div_eq_mul_inv]; gcongr
      scale [w0, h1, h2]
    have b : (n:ℝ)^(-(3/4):ℝ) ≤ g^2/(n:ℝ)^(1/4:ℝ) := by scale [h1, h2, h4]
    linarith
  refine (measureReal_mono (s₂ := ⋃ i : Places ρ α n, _) fun A hA => ?_).trans
    ((measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun i _ => one i).trans ?_))
  · by_contra c
    refine hA (weight_one Mp fun i => ?_)
    by_contra! h; exact c (Set.mem_iUnion.2 ⟨i, h⟩)
  · rw [sum_const, nsmul_eq_mul, card_univ]
    have := U.places hρ
    calc _ ≤ 2*(16*ρ+2)^2*((n:ℝ)^(1/8:ℝ)*g^2)*((C+1)*(g^2/(n:ℝ)^(1/4:ℝ))) := by gcongr
      _ = 2*(16*ρ+2)^2*(C+1)*((n:ℝ)^(1/8:ℝ)*g^2*(g^2/(n:ℝ)^(1/4:ℝ))) := by ring
      _ ≤ _ := by gcongr; scale [h1, h2, h3]

/-- **The weight controls the counts** at both widths for all shifts of the disk. -/
theorem grid_control {α β B x g : ℝ} {n : ℕ} (U : Units α β B n x g) {d : ℝ} {s : ℕ → ℝ} {z : ℂ} {ρ : ℝ}
    {A : Sample n} (h : ∀ i : Places ρ α n, reg (placeWidth ρ α β n i) (tiltedQ d (s n) (placeShift z ρ α n i) A) ≤
      3*(5*(n*placeWidth ρ α β n i^(4/3:ℝ)))) {w : ℂ} (hw : ‖w‖ ≤ ρ) (b : Bool) :
    let v := if b then thin α n else wide β n
    reg v (tiltedQ d (s n) (shiftAt z w n) A) ≤ 27*(n*v^(4/3:ℝ)) := by
  have np := U.np; have gp := U.gp; have xp := U.xp
  have hp : 0 < mesh α n := by rw [U.mesh_eq]; positivity
  have tp : 0 < thin α n := by rw [U.thin_eq]; positivity
  obtain ⟨i, hi⟩ := grid_near hp (m := side ρ α n) (by
    unfold side; push_cast; exact (Nat.le_ceil _).trans_lt (lt_add_one _)) hw
  have k := h (i, b)
  have l := (U.width_bounds (ρ := ρ) (i, b)).1
  change reg (if b then thin α n else wide β n) _ ≤ 3*(5*(n*(if b then thin α n else wide β n)^_)) at k
  change thin α n ≤ (if b then thin α n else wide β n) at l
  intro v
  change reg v _ ≤ 3*(5*(n*v^_)) at k
  change _ ≤ v at l
  have vp := tp.trans_le l
  have sp : 0 < √(n:ℝ) := sqrt_pos.2 np
  let c : ℂ := -((w-grid ρ (mesh α n) i)/((√n:ℝ):ℂ))
  have eq : tiltedQ d (s n) (shiftAt z w n) A = tiltedQ d (s n) (placeShift z ρ α n (i, b)) A+c • 1 := by
    ext a e
    simp only [tiltedQ, shifted, placeShift, shiftAt, c, Matrix.add_apply, of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> ring
  have hc : ‖c‖ ≤ 1/4*v := by
    rw [norm_neg, norm_div, Complex.norm_real, norm_of_nonneg sp.le, div_le_iff₀ sp]
    calc _ ≤ 2*(√n*thin α n/8) := hi
      _ = 1/4*thin α n*√n := by ring
      _ ≤ _ := by gcongr
  have := reg_shift vp (tiltedQ d (s n) (placeShift z ρ α n (i, b)) A) (by norm_num) hc
  rw [← eq] at this
  have : 0 ≤ n*v^(4/3:ℝ) := by positivity
  linarith

end SparseEdge.Nearby.First
