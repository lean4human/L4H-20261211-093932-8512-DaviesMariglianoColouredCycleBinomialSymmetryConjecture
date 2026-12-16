import Mathlib
import Target

open scoped Matrix

private def cycleColors : Fin 6 → Fin 6 := ![0, 0, 1, 0, 1, 1]

private def cycleMatrix (a b d : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![d, a, 0, 0, 0, b;
     a, d, a, 0, 0, 0;
     0, a, d, b, 0, 0;
     0, 0, b, d, a, 0;
     0, 0, 0, a, d, b;
     b, 0, 0, 0, b, d]

private theorem cycleAdjugate (a b d : ℂ) :
    (cycleMatrix a b d).adjugate 1 5 = (cycleMatrix a b d).adjugate 2 4 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.submatrix_apply, Matrix.det_fin_zero]
  norm_num [cycleMatrix, Fin.succAbove]
  ring

private theorem inversePair (a b d : ℂ) (X : Matrix (Fin 6) (Fin 6) ℂ)
    (hAX : cycleMatrix a b d * X = 1) (hXA : X * cycleMatrix a b d = 1) :
    X 1 5 = X 2 4 := by
  let A := cycleMatrix a b d
  have hdet := congrArg Matrix.det hAX
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have hne : A.det ≠ 0 := by
    intro h
    change (cycleMatrix a b d).det = 0 at h
    rw [h, zero_mul] at hdet
    exact zero_ne_one hdet
  have hadj : A.adjugate = A.det • X := calc
    A.adjugate = X * (A * A.adjugate) := by rw [← Matrix.mul_assoc, hXA, Matrix.one_mul]
    _ = A.det • X := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have h := cycleAdjugate a b d
  change A.adjugate 1 5 = A.adjugate 2 4 at h
  rw [hadj] at h
  exact mul_left_cancel₀ hne h

private theorem cycleMatrix_eq (w : Fin 6 → ℂ) (d : ℂ) :
    let next (i : Fin 6) : Fin 6 := ⟨(i.val + 1) % 6, by omega⟩
    (fun i j : Fin 6 =>
      if i = j then d
      else if j = next i then w (cycleColors i)
      else if i = next j then w (cycleColors j)
      else 0) = cycleMatrix (w 0) (w 1) d := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem colourMatrixNoPair (σ : Equiv.Perm (Fin 6))
    (h : ∀ u v, cycleMatrix 1 2 3 (σ u) (σ v) = cycleMatrix 1 2 3 u v)
    (hp : σ 1 = 2 ∨ σ 1 = 4) : False := by
  have hs : ∑ j, cycleMatrix 1 2 3 (σ 1) j ^ 2 = ∑ j, cycleMatrix 1 2 3 1 j ^ 2 := calc
    _ = ∑ j, cycleMatrix 1 2 3 (σ 1) (σ j) ^ 2 :=
      (Equiv.sum_comp σ (fun j => cycleMatrix 1 2 3 (σ 1) j ^ 2)).symm
    _ = _ := by simp only [h]
  rcases hp with h2 | h4
  · rw [h2] at hs
    norm_num [Fin.sum_univ_succ, cycleMatrix] at hs
  · rw [h4] at hs
    norm_num [Fin.sum_univ_succ, cycleMatrix] at hs

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hmain := h 6 (by decide) cycleColors 1 5 2 4 (by decide) 1 1
    (by norm_num) (by norm_num)
  obtain ⟨_, σ, hσ, hpair⟩ := hmain (by
    intro w d X hx hy
    have hAX : cycleMatrix (w 0) (w 1) d * X = 1 := by
      rw [← cycleMatrix_eq]
      exact hx
    have hXA : X * cycleMatrix (w 0) (w 1) d = 1 := by
      rw [← cycleMatrix_eq]
      exact hy
    simpa only [one_mul] using inversePair (w 0) (w 1) d X hAX hXA)
  have hpres (u v : Fin 6) : cycleMatrix 1 2 3 (σ u) (σ v) = cycleMatrix 1 2 3 u v := by
    let w : Fin 6 → ℂ := ![1, 2, 0, 0, 0, 0]
    have hm := congrFun (congrFun (cycleMatrix_eq w 3) (σ u)) (σ v)
    have hn := congrFun (congrFun (cycleMatrix_eq w 3) u) v
    exact hm.symm.trans ((hσ w 3 u v).trans hn)
  exact colourMatrixNoPair σ hpres (hpair.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
