module

public import SparseEdge.Giant.OuterLimit

@[expose] public section


/-! # The properties of the outer block

The structure `Outer` collects what is used of the inverse S of the block M[O,O]: v‖S‖² is close to p/(1-p), where v is
the variance of the entries of M, the number 1-μ∑S is not small, where μ is their mean, and S has at most C log n
nonzero entries in every row and column, all of size at most C log n. This holds with high probability if |z_n| → 1
(`outer_facts`). The first number is g-1, so the square of an inverse norm grows by the factor g when the rows of the outer
block are added. The mean square of the column sums of S is bounded, up to a small probability (`outer_columns`). -/
open Finset Matrix Real MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace SparseEdge.Giant
open SingularValues Walks Green.Micro
variable {d p : ℝ} {z : ℕ → ℂ}

/-- The properties of the outer block. -/
structure Outer (d p L η : ℝ) {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ) : Prop where
  trace : |bitVar d.toNNReal (edgeProb d.toNNReal n)*frob S-p/(1-p)| ≤ η
  total : 1/3 ≤ ‖1-(((edgeProb d.toNNReal n : ℝ)/√d : ℝ) : ℂ)*∑ i, ∑ j, S i j‖
  sparse : Sparse L S

/-- For large n the shifts are in the annulus. -/
lemma annulus_of (hd : 1 < d) (hz : Tendsto (fun n => ‖z n‖) atTop (𝓝 1)) : ∀ᶠ n in atTop, Annulus d (z n) := by
  filter_upwards [hz.eventually_const_le (rad_lt_one hd), hz.eventually_le_const one_lt_two] with n a b using ⟨a, b⟩

variable (hd : 1 < d) (h : Root d p) (hz : Tendsto (fun n => ‖z n‖) atTop (𝓝 1))
include hd h hz

/-- **The properties of the outer block.** -/
theorem outer_facts : ∃ C, 0 < C ∧ ∀ η > 0, ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w →
    Outer d p (C*log x.1) η (outer O d (z x.1) x.2) := by
  have d0 : 0 < d := by linarith
  have sd : 0 < √d := sqrt_pos.2 d0
  have p1 : 0 < 1-p := sub_pos.2 h.lt_one
  obtain ⟨C, C0, hC⟩ := outer_ready hd h
  refine ⟨C, C0, fun η hη => ?_⟩
  let ϑ := min (η/8) (1/(12*√d))
  have ϑ0 : 0 < ϑ := by positivity
  have lim : Tendsto (fun n : ℕ => (1-d/n)*(‖z n‖^2)⁻¹*(p*(1-p/‖z n‖^2)⁻¹)) atTop (𝓝 (p/(1-p))) := by
    have a := (hz.pow 2).inv₀ (by norm_num)
    have b := (((a.const_mul p).const_sub 1).inv₀ (by simpa using p1.ne')).const_mul p
    simpa [div_eq_mul_inv] using (((tendsto_const_div_atTop_nhds_zero_nat d).const_sub 1).mul a).mul b
  filter_upwards [hC, outer_law hd h ϑ0, tendsto_index.eventually (annulus_of hd hz),
    tendsto_index.eventually (hz.eventually_const_le one_half_lt_one),
    tendsto_index.eventually ((tendsto_iff_norm_sub_tendsto_zero.1 lim).eventually_le_const (half_pos hη)),
    tendsto_index.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop d)]
    with ⟨n, A⟩ hC law an z1 g dn O w s
  dsimp only at *
  have n0 : (0:ℝ) < n := d0.trans_le dn
  obtain ⟨t, low⟩ := hC O w s
  obtain ⟨F, G⟩ := law O w s _ an
  have hq := edgeProb_eq d0 dn
  have z0 : z n ≠ 0 := by rw [← norm_pos_iff]; linarith
  refine ⟨?_, ?_, outer_sparse (low _ an) (by positivity) t le_rfl le_rfl⟩
  · set f := frob (outer O d (z n) A)
    set T := (1-p/‖z n‖^2)⁻¹
    have zi : (‖z n‖^2)⁻¹ ≤ 4 := inv_le_of_inv_le₀ (by norm_num) (by nlinarith)
    have x0 : 0 ≤ 1-d/n := sub_nonneg.2 ((div_le_one n0).2 dn)
    have x1 : 1-d/n ≤ 1 := by linarith [show 0 ≤ d/n by positivity]
    have e : bitVar d.toNNReal (edgeProb d.toNNReal n)*f-p/(1-p) = (1-d/n)*(‖z n‖^2)⁻¹*((‖z n‖^2*f-p*n*T)/n)+
        ((1-d/n)*(‖z n‖^2)⁻¹*(p*T)-p/(1-p)) := by
      rw [bitVar, hq, Real.coe_toNNReal d d0.le]; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ?_ g).trans_eq (add_halves η))
    rw [abs_mul, abs_div, abs_of_pos n0, abs_of_nonneg (by positivity)]
    calc _ ≤ 1*4*(η/8) := mul_le_mul (mul_le_mul x1 zi (by positivity) zero_le_one)
            ((div_le_iff₀ n0).2 (F.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) n0.le)))
            (by positivity) (by norm_num)
      _ = _ := by ring
  · set U := ∑ i, ∑ j, outer O d (z n) A i j
    set t := √d*p/z n with ht
    have t1 : ‖t‖ < 1 := (an.ratio hd h).2
    have t2 : 1-t ≠ 0 := fun c => by rw [← sub_eq_zero.1 c, norm_one] at t1; exact lt_irrefl _ t1
    have q : (((edgeProb d.toNNReal n : ℝ)/√d : ℝ) : ℂ) = √d/n := by
      rw [hq, div_right_comm, div_sqrt]; push_cast; rfl
    have e : (1-t)⁻¹ = 1-√d/n*U+√d/(z n*n)*(z n*U+p*n*(1-t)⁻¹) := by
      have nc : (n:ℂ) ≠ 0 := by exact_mod_cast n0.ne'
      have e : √d/(z n*n)*(z n*U+p*n*(1-t)⁻¹) = √d/n*U+√d*p/z n*(1-t)⁻¹ := by field_simp
      rw [e, ← ht]; field_simp; ring
    have low : 1/2 ≤ ‖(1-t)⁻¹‖ := by
      rw [norm_inv, one_div]
      refine inv_anti₀ (norm_pos_iff.2 t2) ((norm_sub_le _ _).trans ?_)
      rw [norm_one]; linarith
    have r : ‖√d/(z n*n)*(z n*U+p*n*(1-t)⁻¹)‖ ≤ 1/6 := by
      have zi : ‖z n‖⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
      rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg sd.le]
      calc _ ≤ √d/(‖z n‖*n)*(1/(12*√d)*n) := by
            gcongr; exact G.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) n0.le)
        _ = ‖z n‖⁻¹/12 := by field_simp
        _ ≤ _ := by linarith
    rw [q]
    rw [e] at low
    linarith [norm_add_le (1-√d/n*U) (√d/(z n*n)*(z n*U+p*n*(1-t)⁻¹))]

/-- **The column sums of the outer block.** -/
theorem outer_columns {η : ℝ} (hη : 0 < η) : ∃ K, 0 < K ∧ ∀ᶠ n in atTop,
    (bernoulliMatrix n (edgeProb d.toNNReal n)).real
      {A | ¬∀ O w, Split A O w → ∑ j, ‖∑ i, outer O d (z n) A i j‖^2 ≤ K*n} ≤ η := by
  have d0 : 0 < d := by linarith
  have r0 := rad_pos d0
  obtain ⟨C, C0, hC⟩ := outer_ready hd h
  obtain ⟨L, L0, hL⟩ := squares_likely hd h (half_pos hη)
  refine ⟨2*((rad d^2)⁻¹*L+1), by positivity, ?_⟩
  have key : ∀ᶠ x in sparse d, ∀ O w, Split x.2 O w → squares O x.2 ≤ L*x.1 →
      ∑ j, ‖∑ i, outer O d (z x.1) x.2 i j‖^2 ≤ 2*((rad d^2)⁻¹*L+1)*x.1 := by
    filter_upwards [hC, few_bad hd h, tendsto_index.eventually (annulus_of hd hz),
      tendsto_index.eventually (log_small C 3 C0)] with ⟨n, A⟩ hC fb an small O w s sq
    dsimp only at *
    have b : (#(bad O A)*(C*log n))^2 ≤ n := by
      refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (fb O w s) (by positivity)) 2).trans ?_
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) small) C0
      ring
    refine (outer_col ((hC O w s).2 _ an) (by positivity) (an.decay hd).1 d0.le).trans ?_
    calc _ ≤ 2*((rad d^2)⁻¹*(L*n)+n) := by gcongr; exacts [sum_nonneg fun _ _ => sq_nonneg _, an.1]
      _ = _ := by ring
  filter_upwards [hL, (eventually_inProbability.1 key).eventually_le_const (half_pos hη)] with n a b
  calc _ ≤ (bernoulliMatrix n (edgeProb d.toNNReal n)).real ({A | ¬∀ O w, Split A O w → squares O A ≤ L*n} ∪
        {A | ¬∀ O w, Split A O w → squares O A ≤ L*n → ∑ j, ‖∑ i, outer O d (z n) A i j‖^2 ≤
          2*((rad d^2)⁻¹*L+1)*n}) := by
        refine measureReal_mono (fun A hA => ?_) (measure_ne_top _ _)
        by_contra c
        rw [Set.mem_union, not_or] at c
        exact hA fun O w s => not_not.1 c.2 O w s (not_not.1 c.1 O w s)
    _ ≤ η/2+η/2 := (measureReal_union_le _ _).trans (add_le_add a b)
    _ = η := add_halves η

end SparseEdge.Giant
