module

public import SparseEdge.Balance.Budgets
public import SparseEdge.Entrance.Sparse
public import SparseEdge.Noise.TypicalRates
public import SparseEdge.TraceLaw.Count

@[expose] public section


/-! # The traces of the process

The process law needs the trace law at two widths, for all tilts `s ≤ n^(1/8)`.

* At widths η between n^(-9/20) and n^(-1/3) the cubic term dominates. The root has the order η^(1/3), which bounds the
  count (`sparse_count_at`).
* At the entrance the drift `T/√n` dominates, and the count at the width `√k T n^(-3/4)` is close to `k T`
  (`entrance_mass`). This gives the entrance event (`entrance_at`, and `entrance` at T = n^(1/16)). -/
noncomputable section
open MeasureTheory Finset Filter Topology Real
open scoped NNReal
namespace SparseEdge.TraceLaw
open MicroLaw Resolvent
open MicroLaw.Signed MicroLaw.Drift MicroLaw.Replace Green.Micro SingularValues
variable {d : ℝ≥0} {n : ℕ} {O s : ℝ} {z : ℂ}
variable {Γ : Type*} {x : Γ → ℕ → ℂ} {o : Γ → ℕ → ℝ}

/-- The shifts of the process law lie in the critical window. -/
lemma window_of (ho : ∀ i n, |o i n| ≤ O) (hs : s ∈ Set.Icc 0 (size n^(1/8:ℝ))) (i : Γ)
    (rad : ‖x i (n+1)‖^2 = 1+o i (n+1)/√(n+1:ℕ)) : Window n O s (x i (n+1)) := by
  refine ⟨hs,?_⟩
  rw [rad,add_sub_cancel_left,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (ho _ _) (sqrt_nonneg _)

/-- **The count at widths η far above n^(-3/4)** is at most 4nη^(4/3), for all tilts of the window. -/
theorem sparse_count_at (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖x i n‖^2 = 1+o i n/√n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Set.Icc 0 ((n:ℝ)^(1/8:ℝ)), ∀ i, ∀ η ∈ Set.Icc ((n:ℝ)^(-(9/20):ℝ)) ((n:ℝ)^(-(1/3):ℝ)),
      (bernoulliMatrix n (tilt d s n)).real {A | 4*(n*η^(4/3:ℝ)) < reg η (tiltedQ d s (x i n) A)} ≤ C/(n*η^(4/3:ℝ)) := by
  obtain ⟨C,C0,law⟩ := trace_law hd O (by norm_num : (0:ℝ) < 1/2)
  have c1 := one_le_coeff hd
  refine ⟨2*coeff d*C+1,by positivity,ev_succ ?_⟩
  filter_upwards [law,drift_le hd O,(tendsto_add_atTop_nat 1).eventually rad,
    size_large (by norm_num : (0:ℝ) < 2/5) (4*coeff d),size_large (by norm_num : (0:ℝ) < 1/8) (2*O+2),
    size_large (by norm_num : (0:ℝ) < 3/40) 2] with n law dr rad b1 b2 b3 s hs i η ⟨w0,w1⟩
  have N1 := one_le_size n
  have np := size_pos n
  change size n^(-(9/20):ℝ) ≤ η at w0
  change η ≤ size n^(-(1/3):ℝ) at w1
  change s ∈ Set.Icc 0 (size n^(1/8:ℝ)) at hs
  have W : Window n O s (x i (n+1)) := window_of ho hs i (rad i)
  have dr := dr s _ W
  have ηp : 0 < η := (by positivity : 0 < size n^(-(9/20):ℝ)).trans_le w0
  have flat : |drift n d s (x i (n+1))| ≤ η^(2/3:ℝ) := by
    have : s+2*O+2 ≤ 2*size n^(1/8:ℝ) := by linarith [hs.2]
    refine ((le_div_iff₀ (sqrt_pos.2 np)).2 (dr.trans this)).trans ?_
    scale [N1,b3,w0]
  obtain ⟨r,root⟩ := root_exists hd ηp (drift n d s (x i (n+1)))
  have rp := root.1
  have up := root_cube hd ηp (neg_le_of_abs_le flat) root
  have low := root_low hd ηp root flat
  have e : size n*η^(4/3:ℝ) = size n*η*η^(1/3:ℝ) := by scale []
  have mass : size n*η^(4/3:ℝ) ≤ 2*coeff d*(size n*η*r) := by
    calc _ = size n*η*η^(1/3:ℝ) := e
      _ ≤ size n*η*(2*coeff d*r) := by gcongr
      _ = _ := by ring
  have top : size n*η*r ≤ 2*(size n*η^(4/3:ℝ)) := by
    calc _ ≤ size n*η*(2*η^(1/3:ℝ)) := by gcongr
      _ = _ := by rw [e]; ring
  have bound := law s _ W η ⟨by scale [N1,w0],by scale [N1,w1]⟩ r (neg_le_of_abs_le flat) root
  have mp : 0 < size n*η*r := by positivity
  have big : 4*coeff d ≤ size n*η^(4/3:ℝ) := b1.trans (by scale [N1,w0])
  change (bernoulliMatrix (n+1) (tilt d s (n+1))).real {A | 4*(size n*η^(4/3:ℝ)) < _} ≤ _/(size n*η^(4/3:ℝ))
  refine (measureReal_mono fun A hA => ?_).trans (bound.trans ?_)
  · by_contra far
    have near := (abs_le.1 (count_near ηp rp far)).2
    have : 1/(size n*η*r) ≤ 1/2 := one_div_le_one_div_of_le two_pos (by nlinarith)
    have := (div_le_iff₀ mp).1 (by linarith : reg η (tiltedQ d s (x i (n+1)) A)/(size n*η*r) ≤ 2)
    have hA : 4*(size n*η^(4/3:ℝ)) < reg η (tiltedQ d s (x i (n+1)) A) := hA
    linarith
  · have m0 : 0 < size n*η^(4/3:ℝ) := by positivity
    have e₁ : C/(size n*η*r) ≤ 2*coeff d*C/(size n*η^(4/3:ℝ)) := by
      rw [div_le_div_iff₀ mp m0]
      calc _ ≤ C*(2*coeff d*(size n*η*r)) := by gcongr
        _ = _ := by ring
    have e₂ : size n^(-(3/4):ℝ) ≤ 1/(size n*η^(4/3:ℝ)) := by scale [N1,w1]
    rw [add_div]; exact add_le_add e₁ e₂

/-- The predicted count at the entrance. The drift `T/√N` dominates the cubic term. -/
lemma entrance_mass {N t k w r : ℝ} (hN : 0 < N) (ht : 0 < t) (hk : 0 < k) (c0 : 0 ≤ coeff d)
    (large : 8*(coeff d*k) ≤ t) (near : |w*√N-t| ≤ t/8) (h : Root d (√k*t*(N^(-(1/4):ℝ))^3) w r) :
    2/3*(k*t) ≤ N*(√k*t*(N^(-(1/4):ℝ))^3)*r ∧ N*(√k*t*(N^(-(1/4):ℝ))^3)*r ≤ 3/2*(k*t) := by
  obtain ⟨rp,e⟩ := h
  obtain ⟨g,g0,rfl⟩ : ∃ g, 0 < g ∧ k = g^2 := ⟨√k,sqrt_pos.2 hk,(sq_sqrt hk.le).symm⟩
  obtain ⟨q,q0,rfl⟩ : ∃ q, 0 < q ∧ N = q^4 := ⟨N^(1/4:ℝ),by positivity,by scale []⟩
  rw [show √(q^4) = q^2 by scale []] at near
  rw [show (q^4)^(-(1/4):ℝ) = 1/q by scale [],sqrt_sq g0.le] at *
  obtain ⟨Y,Y0,rfl⟩ : ∃ Y, 0 < Y ∧ r = g*Y/q := ⟨q*r/g,by positivity,by field_simp⟩
  rw [show q^4*(g*t*(1/q)^3)*(g*Y/q) = g^2*t*Y by field_simp]
  have e : coeff d*g^2*Y^3+w*q^2*Y = t := by field_simp at e ⊢; linear_combination e
  have near := abs_le.1 near
  have kt : 0 < g^2*t := by positivity
  have up : Y ≤ 3/2 := by
    have : 0 ≤ coeff d*g^2*Y^3 := by positivity
    by_contra! h
    nlinarith
  have low : 2/3 ≤ Y := by
    by_contra! h
    have : coeff d*g^2*Y^3 ≤ t/8*1 := mul_le_mul (by linarith) (pow_le_one₀ Y0.le (by linarith))
      (by positivity) (by positivity)
    nlinarith
  constructor <;> nlinarith

/-- The count at the entrance is comparable to `k t`, for every large tilt `t` of the window. -/
lemma entrance_count (hd : 1 < (d:ℝ)) (O : ℝ) : ∃ B C : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ t z,
    B ≤ t → Window n O t z → ∀ k ∈ Set.Icc (1/2:ℝ) 3, (fullLaw n d t).real
      {A | reg (√k*t*(size n^(-(1/4):ℝ))^3) (tiltedQ d t z A)/(k*t) ∉ Set.Icc (1/2:ℝ) 2} ≤ C/t := by
  obtain ⟨C,C0,law⟩ := trace_law hd O (by norm_num : (0:ℝ) < 1/8)
  have c1 := one_le_coeff hd
  refine ⟨max 72 (max (8*(2*O+2)) (24*coeff d)),3*C+1,by positivity,?_⟩
  filter_upwards [law,drift_tilt hd O] with n law dr t z ht W k ⟨k1,k3⟩
  obtain ⟨b1,b2,b3⟩ : 72 ≤ t ∧ 8*(2*O+2) ≤ t ∧ 24*coeff d ≤ t := by simpa using ht
  have np := size_pos n
  have st := W.tilt.2
  have near := dr t z W
  have ηp : 0 < √k*t*(size n^(-(1/4):ℝ))^3 := by positivity
  obtain ⟨r,root⟩ := root_exists hd ηp (drift n d t z)
  have mass := entrance_mass np (by linarith) (by linarith) (zero_le_one.trans c1) (by nlinarith)
    (near.trans (by linarith)) root
  have pos : 0 < drift n d t z :=
    pos_of_mul_pos_left (by linarith [(abs_le.1 near).1] : 0 < _*√(size n)) (sqrt_nonneg _)
  have bound := law t z W _ ⟨by scale [k1,b1],by scale [k3,b1,st]⟩ r
    (by linarith [rpow_nonneg ηp.le (2/3:ℝ)]) root
  have kt : 0 < k*t := mul_pos (by linarith) (by linarith)
  have low : t/3 ≤ size n*(√k*t*(size n^(-(1/4):ℝ))^3)*r := by nlinarith
  have small := one_div_le_one_div_of_le (by linarith) low
  refine ((measureReal_mono fun A hA => ?_).trans bound).trans ?_
  · by_contra h
    have : 1/(t/3) ≤ 1/24 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h := abs_le.1 ((count_near ηp root.1 h).trans (by linarith : _ ≤ (1/6:ℝ)))
    have mp := (mul_pos (by norm_num) kt).trans_le mass.1
    have l := (le_div_iff₀ mp).1 (sub_le_iff_le_add.2 (neg_le_sub_iff_le_add.1 h.1))
    have u := (div_le_iff₀ mp).1 (sub_le_iff_le_add.1 h.2)
    exact hA ⟨(le_div_iff₀ kt).2 (by linarith),(div_le_iff₀ kt).2 (by linarith)⟩
  · rw [add_div]
    exact add_le_add ((div_le_div_of_nonneg_left C0 (by linarith) low).trans_eq (by field_simp))
      (by scale [st,b1])

/-- **The entrance.** All counts of the entrance event are close to their predictions up to the probability C/T, at the
time T = n^θ for θ ≤ 1/8 and the scale n^(-3/4). -/
theorem entrance_at [Fintype Γ] (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖x i n‖^2 = 1+o i n/√n) {θ : ℝ} (θ0 : 0 < θ) (θ8 : θ ≤ 1/8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, (tiltedLaw d (Closing.power θ) n).real
      {w | ¬Inner d (Closing.power θ) Closing.scale x n w} ≤ C/Closing.power θ n := by
  obtain ⟨B,C,B0,law⟩ := entrance_count hd O
  have sub := tendsto_add_atTop_nat 1
  refine ⟨Fintype.card (Idx Γ)*|C|,by positivity,ev_succ ?_⟩
  filter_upwards [law,sub.eventually (Closing.power_slow θ8),sub.eventually Closing.scaling,sub.eventually rad,
    ((Closing.power_large θ0).comp sub).eventually_ge_atTop B] with n law st sc rad large
  have tp : 0 < Closing.power θ (n+1) := B0.trans_le large
  have ap : 0 < Closing.scale (n+1) := by rw [sc]; positivity
  have half (i : Idx Γ) : 1/2 ≤ wd i := by
    obtain ⟨i,j,b⟩ := i
    fin_cases j <;> cases b <;> norm_num [wd]
  have count (i : Idx Γ) := law (Closing.power θ (n+1)) (x i.1 (n+1)) large
    (window_of ho ⟨tp.le,st⟩ i.1 (rad i.1)) (wd i) ⟨half i,(wd_bound i).2⟩
  refine (measureReal_mono (s₂ := ⋃ i : Idx Γ, _) fun w hw => ?_).trans
    ((measureReal_iUnion_fintype_le _).trans ((sum_le_sum fun i _ => count i).trans ?_))
  · obtain ⟨i,hi⟩ := not_forall.1 hw
    simp only [sampleAt,ratio_reg _ ap tp (wd_bound i).1] at hi
    rw [sc] at hi
    exact Set.mem_iUnion.2 ⟨i,hi⟩
  rw [sum_const,nsmul_eq_mul,card_univ,← mul_div_assoc]
  gcongr
  exact le_abs_self C

/-- **The entrance**, at the time n^(1/16), with the error `fine`. -/
theorem entrance [Fintype Γ] (hd : 1 < (d:ℝ)) (ho : ∀ i n, |o i n| ≤ O)
    (rad : ∀ᶠ n : ℕ in atTop, ∀ i, ‖x i n‖^2 = 1+o i n/√n) : ∀ᶠ n in atTop,
      (tiltedLaw d Closing.time n).real {w | ¬Inner d Closing.time Closing.scale x n w} ≤ Closing.fine n := by
  obtain ⟨C,-,h⟩ := entrance_at (x := x) hd ho rad (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  filter_upwards [h,Closing.cap_large.eventually_ge_atTop C,eventually_gt_atTop 0] with n h big hn
  have x1 := Closing.cap_one hn
  refine h.trans ?_
  change C/Closing.time n ≤ _
  rw [Closing.time_pow hn,Closing.fine]
  calc _ ≤ Closing.cap n/Closing.cap n^64 := by gcongr
    _ ≤ _ := by scale [x1]

end SparseEdge.TraceLaw
