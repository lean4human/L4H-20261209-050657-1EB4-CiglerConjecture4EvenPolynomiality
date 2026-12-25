import Mathlib
import Target


private lemma nat_succ_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  have h := Nat.add_one_mul_choose_eq n k
  linarith

private lemma catalanPowerCoeff_zero (r : ℕ) (hr : 1 ≤ r) :
    CiglerConjecture4Even.catalanPowerCoeff r 0 = 1 := by
  unfold CiglerConjecture4Even.catalanPowerCoeff
  simp only [le_refl, ↓reduceIte, Int.toNat_zero, Nat.cast_zero, mul_zero, zero_add,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  exact div_self hr0

private lemma catalanPowerCoeff_neg (r : ℕ) (t : ℤ) (ht : t < 0) :
    CiglerConjecture4Even.catalanPowerCoeff r t = 0 := by
  unfold CiglerConjecture4Even.catalanPowerCoeff
  simp [not_le.mpr ht]

private lemma catalanPowerCoeff_eq_choose_sub (r : ℕ) (hr : 1 ≤ r) (t : ℕ) :
    CiglerConjecture4Even.catalanPowerCoeff r (t : ℤ) =
      ((2 * t + r - 1).choose t : ℚ) -
        if t = 0 then 0 else ((2 * t + r - 1).choose (t - 1) : ℚ) := by
  unfold CiglerConjecture4Even.catalanPowerCoeff
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rcases t with _ | t
  · simp only [Nat.cast_zero, mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one,
      ↓reduceIte, sub_zero]
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    exact div_self hr0
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hden : (2 * ((t + 1 : ℕ) : ℚ) + (r : ℚ)) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    have hsub1 : 2 * (t + 1) + r - 1 + 1 = 2 * (t + 1) + r := by omega
    have h1 : (2 * (t + 1) + r) * (2 * (t + 1) + r - 1).choose (t + 1) =
        (t + 1 + r) * (2 * (t + 1) + r).choose (t + 1) := by
      have hsym1 : (2 * (t + 1) + r - 1).choose (t + 1) =
          (2 * (t + 1) + r - 1).choose (t + r) := by
        rw [← Nat.choose_symm (by omega : t + 1 ≤ 2 * (t + 1) + r - 1)]
        congr 1; omega
      have hsym2 : (2 * (t + 1) + r).choose (t + 1) =
          (2 * (t + 1) + r).choose (t + 1 + r) := by
        rw [← Nat.choose_symm (by omega : t + 1 ≤ 2 * (t + 1) + r)]
        congr 1; omega
      rw [hsym1, hsym2]
      have hE := nat_succ_mul_choose (2 * (t + 1) + r - 1) (t + r)
      rw [hsub1] at hE
      have hF : t + r + 1 = t + 1 + r := by omega
      rw [hF] at hE
      exact hE
    have h2 : (2 * (t + 1) + r) * (2 * (t + 1) + r - 1).choose t =
        (t + 1) * (2 * (t + 1) + r).choose (t + 1) := by
      have hE := nat_succ_mul_choose (2 * (t + 1) + r - 1) t
      rw [hsub1] at hE
      exact hE
    have h1q : (2 * ((t + 1 : ℕ) : ℚ) + (r : ℚ)) * ((2 * (t + 1) + r - 1).choose (t + 1) : ℚ) =
        (((t + 1 : ℕ) : ℚ) + (r : ℚ)) * ((2 * (t + 1) + r).choose (t + 1) : ℚ) := by
      exact_mod_cast h1
    have h2q : (2 * ((t + 1 : ℕ) : ℚ) + (r : ℚ)) * ((2 * (t + 1) + r - 1).choose t : ℚ) =
        ((t + 1 : ℕ) : ℚ) * ((2 * (t + 1) + r).choose (t + 1) : ℚ) := by
      exact_mod_cast h2
    linarith

private lemma catalanPowerCoeff_one (t : ℕ) :
    CiglerConjecture4Even.catalanPowerCoeff 1 (t : ℤ) = (catalan t : ℚ) := by
  unfold CiglerConjecture4Even.catalanPowerCoeff
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, Nat.cast_one]
  have hcat : (t + 1) * catalan t = (2 * t).choose t := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom t)
  have hch : (t + 1) * (2 * t + 1).choose t = (2 * t + 1) * (2 * t).choose t := by
    have h1 := nat_succ_mul_choose (2 * t) t
    have h2 : (2 * t + 1).choose (t + 1) = (2 * t + 1).choose t := by
      rw [← Nat.choose_symm (by omega : t + 1 ≤ 2 * t + 1)]
      congr 1; omega
    rw [h2] at h1
    linarith
  have hden : (2 * (t : ℚ) + 1) ≠ 0 := by positivity
  have hden2 : ((t : ℚ) + 1) ≠ 0 := by positivity
  have hcatq : ((t : ℚ) + 1) * (catalan t : ℚ) = ((2 * t).choose t : ℚ) := by
    exact_mod_cast hcat
  have hchq : ((t : ℚ) + 1) * ((2 * t + 1).choose t : ℚ) =
      (2 * (t : ℚ) + 1) * ((2 * t).choose t : ℚ) := by
    exact_mod_cast hch
  rw [div_mul_eq_mul_div, one_mul, div_eq_iff hden]
  apply mul_left_cancel₀ hden2
  calc ((t : ℚ) + 1) * ((2 * t + 1).choose t : ℚ)
      = (2 * (t : ℚ) + 1) * ((2 * t).choose t : ℚ) := hchq
    _ = (2 * (t : ℚ) + 1) * (((t : ℚ) + 1) * (catalan t : ℚ)) := by rw [← hcatq]
    _ = ((t : ℚ) + 1) * ((catalan t : ℚ) * (2 * (t : ℚ) + 1)) := by ring

private lemma catalanPowerCoeff_rec (r : ℕ) (hr : 1 ≤ r) (t : ℕ) :
    CiglerConjecture4Even.catalanPowerCoeff (r + 1) ((t + 1 : ℕ) : ℤ) -
      CiglerConjecture4Even.catalanPowerCoeff r ((t + 1 : ℕ) : ℤ) =
    CiglerConjecture4Even.catalanPowerCoeff (r + 2) (t : ℤ) := by
  rw [catalanPowerCoeff_eq_choose_sub (r + 1) (by omega) (t + 1),
      catalanPowerCoeff_eq_choose_sub r hr (t + 1),
      catalanPowerCoeff_eq_choose_sub (r + 2) (by omega) t]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rcases t with _ | t
  · simp only [mul_one, mul_zero, zero_add, Nat.choose_zero_right, ↓reduceIte, sub_zero]
    have h1 : 2 + (r + 1) - 1 = r + 2 := by omega
    have h2 : 2 + r - 1 = r + 1 := by omega
    rw [h1, h2, Nat.choose_one_right, Nat.choose_one_right]
    push_cast
    ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : 2 * (t + 1 + 1) + (r + 1) - 1 = (2 * (t + 1 + 1) + r - 1) + 1 := by omega
    have h2 : 2 * (t + 1) + (r + 2) - 1 = 2 * (t + 1 + 1) + r - 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, Nat.choose_succ_succ]
    push_cast
    ring

private lemma ps_coeff_X_mul_succ (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_X_pow_mul']
  simp

private noncomputable def catSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

private lemma catSeries_eq :
    catSeries = 1 + PowerSeries.X * catSeries ^ 2 := by
  ext n
  rcases n with _ | n
  · simp [catSeries, catalan_zero]
  · rw [map_add, PowerSeries.coeff_one, ps_coeff_X_mul_succ, sq, PowerSeries.coeff_mul]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    simp only [catSeries, PowerSeries.coeff_mk, catalan_succ', Nat.cast_sum, Nat.cast_mul]

private noncomputable def catPowSeries (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if r = 0 then (if n = 0 then 1 else 0)
    else CiglerConjecture4Even.catalanPowerCoeff r (n : ℤ)

private lemma catPowSeries_eq_pow (r : ℕ) : catPowSeries r = catSeries ^ r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rcases r with _ | r
    · ext n; simp [catPowSeries, PowerSeries.coeff_one]
    · rcases r with _ | r
      · ext n; simp [catPowSeries, catSeries, catalanPowerCoeff_one]
      · have h0 : catPowSeries r = catSeries ^ r := ih r (by omega)
        have h1 : catPowSeries (r + 1) = catSeries ^ (r + 1) := ih (r + 1) (by omega)
        have hX : PowerSeries.X * catPowSeries (r + 2) =
            PowerSeries.X * catSeries ^ (r + 2) := by
          have hsub : catPowSeries (r + 1) - catPowSeries r =
              PowerSeries.X * catPowSeries (r + 2) := by
            ext n
            rcases n with _ | n
            · rcases r with _ | r
              · simp [catPowSeries, catalanPowerCoeff_zero]
              · simp [catPowSeries, catalanPowerCoeff_zero]
            · rcases r with _ | r
              · rw [map_sub, ps_coeff_X_mul_succ]
                simp only [catPowSeries, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
                  Nat.zero_add, sub_zero]
                have hA := catalanPowerCoeff_one (n + 1)
                have hB : CiglerConjecture4Even.catalanPowerCoeff 2 (n : ℤ) =
                    (catalan (n + 1) : ℚ) := by
                  rw [catalanPowerCoeff_eq_choose_sub 2 (by omega) n]
                  rw [← catalanPowerCoeff_one (n + 1),
                      catalanPowerCoeff_eq_choose_sub 1 (by omega) (n + 1)]
                  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                  rcases n with _ | n
                  · norm_num
                  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                    set m := 2 * (n + 1) + 1
                    have e1 : 2 * (n + 1) + 2 - 1 = m := by omega
                    have e2 : 2 * (n + 1 + 1) = m + 1 := by omega
                    rw [e1, e2]
                    have hc1 : (m + 1).choose (n + 1 + 1) =
                        m.choose (n + 1) + m.choose (n + 1 + 1) :=
                      Nat.choose_succ_succ m (n + 1)
                    have hc2 : (m + 1).choose (n + 1) = m.choose n + m.choose (n + 1) :=
                      Nat.choose_succ_succ m n
                    have hsym : m.choose (n + 1 + 1) = m.choose (n + 1) := by
                      rw [← Nat.choose_symm (by omega : n + 1 + 1 ≤ m)]
                      congr 1; omega
                    rw [hc1, hc2, hsym]
                    push_cast
                    ring
                rw [hA, hB]
              · rw [map_sub, ps_coeff_X_mul_succ]
                simp only [catPowSeries, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
                exact catalanPowerCoeff_rec (r + 1) (by omega) n
          rw [← hsub, h0, h1]
          have hc := catSeries_eq
          have hsubc : catSeries - 1 = PowerSeries.X * catSeries ^ 2 := by
            linear_combination hc
          calc catSeries ^ (r + 1) - catSeries ^ r
              = catSeries ^ r * (catSeries - 1) := by ring
            _ = catSeries ^ r * (PowerSeries.X * catSeries ^ 2) := by rw [hsubc]
            _ = PowerSeries.X * catSeries ^ (r + 2) := by ring
        ext n
        have := congr_arg (PowerSeries.coeff (n + 1)) hX
        simpa [ps_coeff_X_mul_succ] using this

private noncomputable def lucasPoly : ℕ → Polynomial ℚ
  | 0 => 2
  | 1 => 1
  | r + 2 => lucasPoly (r + 1) - Polynomial.X * lucasPoly r

private lemma lucasPoly_natDegree_le (r : ℕ) : (lucasPoly r).natDegree ≤ r / 2 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rcases r with _ | r
    · simp [lucasPoly]
    · rcases r with _ | r
      · simp [lucasPoly]
      · simp only [lucasPoly]
        have h1 : (lucasPoly (r + 1)).natDegree ≤ (r + 1) / 2 := ih (r + 1) (by omega)
        have h2 : (Polynomial.X * lucasPoly r).natDegree ≤ r / 2 + 1 := by
          calc (Polynomial.X * lucasPoly r).natDegree
              ≤ Polynomial.X.natDegree + (lucasPoly r).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 1 + r / 2 := by simp [ih r (by omega)]
            _ = r / 2 + 1 := by omega
        calc (lucasPoly (r + 1) - Polynomial.X * lucasPoly r).natDegree
            ≤ max (lucasPoly (r + 1)).natDegree (Polynomial.X * lucasPoly r).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ (r + 2) / 2 := by omega

private lemma catSeries_isUnit : IsUnit catSeries := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have : PowerSeries.constantCoeff catSeries = 1 := by
    simp [catSeries, catalan_zero]
  rw [this]
  exact isUnit_one

private noncomputable def catSeriesInv : PowerSeries ℚ :=
  ↑(catSeries_isUnit.unit⁻¹)

private lemma catSeriesInv_mul_catSeries : catSeriesInv * catSeries = 1 := by
  change (↑(catSeries_isUnit.unit⁻¹) : PowerSeries ℚ) * ↑catSeries_isUnit.unit = 1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma catSeries_mul_catSeriesInv : catSeries * catSeriesInv = 1 := by
  rw [mul_comm, catSeriesInv_mul_catSeries]

private lemma cat_u_add_v : PowerSeries.X * catSeries + catSeriesInv = 1 := by
  have h : (PowerSeries.X * catSeries + catSeriesInv) * catSeries = 1 * catSeries := by
    calc (PowerSeries.X * catSeries + catSeriesInv) * catSeries
        = PowerSeries.X * catSeries ^ 2 + catSeriesInv * catSeries := by ring
      _ = PowerSeries.X * catSeries ^ 2 + 1 := by rw [catSeriesInv_mul_catSeries]
      _ = 1 + PowerSeries.X * catSeries ^ 2 := by ring
      _ = catSeries := catSeries_eq.symm
      _ = 1 * catSeries := (one_mul _).symm
  have h2 := congr_arg (· * catSeriesInv) h
  simpa [mul_assoc, catSeries_mul_catSeriesInv] using h2

private lemma cat_u_mul_v : (PowerSeries.X * catSeries) * catSeriesInv = PowerSeries.X := by
  rw [mul_assoc, catSeries_mul_catSeriesInv, mul_one]

private lemma cat_pow_add_inv_pow (r : ℕ) :
    (PowerSeries.X * catSeries) ^ r + catSeriesInv ^ r =
      (lucasPoly r : PowerSeries ℚ) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    rcases r with _ | r
    · simp only [lucasPoly, pow_zero]
      change (1 : PowerSeries ℚ) + 1 = ((2 : Polynomial ℚ) : PowerSeries ℚ)
      rw [show (2 : Polynomial ℚ) = (1 : Polynomial ℚ) + 1 by norm_num, Polynomial.coe_add,
          Polynomial.coe_one]
    · rcases r with _ | r
      · simp [lucasPoly, cat_u_add_v]
      · simp only [lucasPoly, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X]
        rw [← ih (r + 1) (by omega), ← ih r (by omega)]
        set u := PowerSeries.X * catSeries
        set v := catSeriesInv
        have huv1 : u + v = 1 := cat_u_add_v
        have huv2 : u * v = PowerSeries.X := cat_u_mul_v
        calc u ^ (r + 2) + v ^ (r + 2)
            = (u + v) * (u ^ (r + 1) + v ^ (r + 1)) - (u * v) * (u ^ r + v ^ r) := by ring
          _ = 1 * (u ^ (r + 1) + v ^ (r + 1)) - PowerSeries.X * (u ^ r + v ^ r) := by
              rw [huv1, huv2]
          _ = (u ^ (r + 1) + v ^ (r + 1)) - PowerSeries.X * (u ^ r + v ^ r) := by rw [one_mul]


private lemma catSeriesInv_pow_coeff_even (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : k + 1 ≤ n) :
    PowerSeries.coeff n (catSeriesInv ^ (2 * k)) =
      - CiglerConjecture4Even.catalanPowerCoeff (2 * k) ((n : ℤ) - (2 * k)) := by
  have hsum := congr_arg (PowerSeries.coeff n) (cat_pow_add_inv_pow (2 * k))
  have hdeg : (lucasPoly (2 * k)).natDegree < n := by
    have := lucasPoly_natDegree_le (2 * k)
    omega
  have hluc : PowerSeries.coeff n (lucasPoly (2 * k) : PowerSeries ℚ) = 0 := by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  rw [map_add, hluc] at hsum
  have hinv : PowerSeries.coeff n (catSeriesInv ^ (2 * k)) =
      - PowerSeries.coeff n ((PowerSeries.X * catSeries) ^ (2 * k)) := by
    linarith
  rw [hinv, mul_pow, ← catPowSeries_eq_pow (2 * k)]
  by_cases hlt : n < 2 * k
  · have h1 : PowerSeries.coeff n (PowerSeries.X ^ (2 * k) * catPowSeries (2 * k)) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr hlt]
    have h2 : CiglerConjecture4Even.catalanPowerCoeff (2 * k) ((n : ℤ) - (2 * k)) = 0 :=
      catalanPowerCoeff_neg _ _ (by omega)
    rw [h1, h2, neg_zero]
  · push Not at hlt
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [hlt, ↓reduceIte, catPowSeries, PowerSeries.coeff_mk,
      show 2 * k ≠ 0 by omega]
    congr 2
    omega
private lemma neg_one_pow_eq_of_mod {R : Type*} [Ring R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private lemma finRotate_pow_val (N k : ℕ) (x : Fin N) :
    (((finRotate N) ^ k) x).val = (x.val + k) % N := by
  rcases N with _ | n
  · exact Fin.elim0 x
  · induction k with
    | zero => simp [Nat.mod_eq_of_lt x.isLt]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply]
      have hadd : (((finRotate (n + 1)) ^ k) x + 1).val =
          ((((finRotate (n + 1)) ^ k) x).val + 1) % (n + 1) := by
        simp [Fin.val_add]
      rw [hadd, ih, Nat.mod_add_mod, add_assoc]

private lemma sign_revPerm (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero =>
    have h1 : (Fin.revPerm : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
    rw [h1]; simp
  | succ m ih =>
    let e : Fin m ≃ {x : Fin (m + 1) // x ≠ Fin.last m} :=
      { toFun := fun i => ⟨i.castSucc, Fin.castSucc_ne_last i⟩
        invFun := fun x => ⟨x.1.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.isLt)
          (fun h => x.2 (Fin.ext h))⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun x => Subtype.ext (Fin.ext rfl) }
    let τ : Equiv.Perm (Fin (m + 1)) :=
      (Fin.revPerm : Equiv.Perm (Fin m)).extendDomain e
    have hdecomp : (Fin.revPerm : Equiv.Perm (Fin (m + 1))) = finRotate (m + 1) * τ := by
      ext z
      rw [Equiv.Perm.mul_apply]
      by_cases hz : z = Fin.last m
      · subst hz
        have hτ : τ (Fin.last m) = Fin.last m :=
          Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simp)
        rw [hτ, finRotate_last, Fin.revPerm_apply, Fin.rev_last]
      · set i : Fin m := ⟨z.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp z.isLt)
          (fun h => hz (Fin.ext h))⟩
        have hz_eq : z = (e i : Fin (m + 1)) := Fin.ext rfl
        have hτ : τ z = (e (Fin.revPerm i) : Fin (m + 1)) := by
          conv_lhs => rw [hz_eq]
          exact Equiv.Perm.extendDomain_apply_image _ e i
        rw [hτ]
        simp only [e, Equiv.coe_fn_mk, Fin.revPerm_apply]
        have hrot : (finRotate (m + 1) i.rev.castSucc).val = (i.rev.val + 1) % (m + 1) := by
          have := finRotate_pow_val (m + 1) 1 i.rev.castSucc
          simpa using this
        rw [hrot, Nat.mod_eq_of_lt (by have := i.rev.isLt; omega), Fin.val_rev, Fin.val_rev]
        have hi : i.val < m := i.isLt
        have hiz : i.val = z.val := rfl
        omega
    rw [hdecomp, map_mul, Units.val_mul, sign_finRotate, Equiv.Perm.sign_extendDomain, ih]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_add,
      Nat.add_sub_cancel]
    have hpar : m + m * (m - 1) / 2 = (m + 1) * m / 2 := by
      rcases m with _ | m
      · simp
      · have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.add_sub_cancel, h1, Nat.add_mul_div_left _ _ (by norm_num)]
        omega
    rw [hpar]

private lemma det_submatrix_rev_cols {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (M.submatrix id Fin.rev).det = (-1 : R) ^ (n * (n - 1) / 2) * M.det := by
  have h : M.submatrix id Fin.rev = M.submatrix id Fin.revPerm := rfl
  rw [h, Matrix.det_permute', sign_revPerm]
  simp [Int.cast_pow, Int.cast_neg, Int.cast_one]

private def blockSwapEquiv (a b : ℕ) : Equiv.Perm (Fin (a + b)) :=
  (finSumFinEquiv (m := a) (n := b)).symm.trans
    ((Equiv.sumComm (Fin a) (Fin b)).trans
      ((finSumFinEquiv (m := b) (n := a)).trans (finCongr (add_comm b a))))

private lemma sign_blockSwapEquiv (a b : ℕ) :
    (Equiv.Perm.sign (blockSwapEquiv a b) : ℤ) = (-1 : ℤ) ^ (a * b) := by
  have hpow : blockSwapEquiv a b = (finRotate (a + b)) ^ b := by
    ext z
    rw [finRotate_pow_val]
    unfold blockSwapEquiv
    simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    by_cases hz : z.val < a
    · have h1 : finSumFinEquiv.symm z = Sum.inl ⟨z.val, hz⟩ := by
        apply finSumFinEquiv.injective
        apply Fin.ext
        simp [finSumFinEquiv_apply_left]
      rw [h1]
      simp only [Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right, Fin.val_natAdd]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hz' : z.val - a < b := by omega
      have h1 : finSumFinEquiv.symm z = Sum.inr ⟨z.val - a, hz'⟩ := by
        apply finSumFinEquiv.injective
        apply Fin.ext
        simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
        omega
      rw [h1]
      simp only [Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left, Fin.val_castAdd]
      have hmod : (z.val + b) % (a + b) = z.val - a := by
        have hlt : z.val - a < a + b := by omega
        have heq : z.val + b = (z.val - a) + (a + b) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      exact hmod.symm
  rw [hpow, map_pow]
  cases hN : a + b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ n =>
    rw [sign_finRotate]
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_mul]
    have hpar : (n * b) % 2 = (a * b) % 2 := by
      rcases b with _ | b
      · simp
      · have hn : n = a + b := by omega
        rw [hn]
        have hbb : 2 ∣ b * (b + 1) := by
          rcases Nat.even_or_odd b with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨r * (2 * r + 1), by ring⟩
          · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
        rcases hbb with ⟨q, hq⟩
        have heq : (a + b) * (b + 1) = a * (b + 1) + 2 * q := by
          linarith [hq]
        omega
    exact neg_one_pow_eq_of_mod hpar

private lemma andrews_wimp_det (s t : ℤ → ℚ)
    (hs_neg : ∀ n < 0, s n = 0) (ht_neg : ∀ n < 0, t n = 0)
    (hs0 : s 0 = 1) (_ht0 : t 0 = 1)
    (hconv : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), s (a : ℤ) * t ((n - a : ℕ) : ℤ) =
      if n = 0 then 1 else 0)
    (M N : ℕ) :
    (Matrix.of fun i j : Fin (N + M + 1) => s ((i : ℤ) + j - M)).det =
      (-1 : ℚ) ^ (N + (M + 1) * M / 2) *
        (Matrix.of fun i j : Fin N => t ((i : ℤ) + j + M + 2)).det := by
  set K := N + M + 1 with hK_def
  let L : Matrix (Fin (K + N)) (Fin (K + N)) ℚ :=
    Matrix.of fun i j => s ((i : ℤ) - j)
  let T : Matrix (Fin (K + N)) (Fin (K + N)) ℚ :=
    Matrix.of fun i j => t ((i : ℤ) - j)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L, hs0]
    · intro i j hij
      simp only [L, Matrix.of_apply]
      have : i.val < j.val := hij
      exact hs_neg _ (by omega)
  have hLT : L * T = 1 := by
    ext i j
    simp only [Matrix.mul_apply, L, T, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : j.val ≤ i.val
    · set d := i.val - j.val with hd_def
      have hfilt : ∑ x : Fin (K + N), s ((i : ℤ) - x) * t ((x : ℤ) - j) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (K + N) => j.val ≤ x.val ∧ x.val ≤ i.val),
            s ((i : ℤ) - x) * t ((x : ℤ) - j) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        by_cases h1 : x.val < j.val
        · rw [ht_neg _ (by omega), mul_zero]
        · rw [hs_neg _ (by omega), zero_mul]
      rw [hfilt]
      have hbij : ∑ x ∈ Finset.univ.filter (fun x : Fin (K + N) => j.val ≤ x.val ∧ x.val ≤ i.val),
            s ((i : ℤ) - x) * t ((x : ℤ) - j) =
          ∑ a ∈ Finset.range (d + 1), s (a : ℤ) * t ((d - a : ℕ) : ℤ) := by
        symm
        apply Finset.sum_nbij' (fun a => ⟨i.val - a, by omega⟩) (fun x => i.val - x.val)
        · intro a ha
          simp only [Finset.mem_range] at ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_range]
          omega
        · intro a ha
          simp only [Finset.mem_range] at ha
          dsimp only
          omega
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          apply Fin.ext
          dsimp only
          omega
        · intro a ha
          simp only [Finset.mem_range] at ha
          dsimp only
          have h1 : (i.val : ℤ) - ((i.val - a : ℕ) : ℤ) = (a : ℤ) := by omega
          have h2 : ((i.val - a : ℕ) : ℤ) - (j.val : ℤ) = ((d - a : ℕ) : ℤ) := by omega
          rw [h1, h2]
      rw [hbij, hconv d]
      by_cases heq : i = j
      · subst heq; simp [hd_def]
      · have hd0 : d ≠ 0 := by
          intro h0; apply heq; exact Fin.ext (by omega)
        simp [heq, hd0]
    · have hne : i ≠ j := fun h => hij (by rw [h])
      simp only [hne, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x _
      by_cases h1 : x.val < j.val
      · rw [ht_neg _ (by omega), mul_zero]
      · rw [hs_neg _ (by omega), zero_mul]
  let P : Matrix (Fin (K + N)) (Fin (K + N)) ℚ :=
    Matrix.of fun i j =>
      if h : j.val < K then (if i = j then 1 else 0)
      else T i ⟨j.val - K, by omega⟩
  let G : Matrix (Fin N) (Fin N) ℚ :=
    Matrix.of fun i j => t ((K + i : ℤ) - j)
  have hP_det : P.det = G.det := by
    let e : Fin K ⊕ Fin N ≃ Fin (K + N) := finSumFinEquiv
    rw [← Matrix.det_submatrix_equiv_self e P]
    have hblk : P.submatrix e e =
        Matrix.fromBlocks (1 : Matrix (Fin K) (Fin K) ℚ)
          (Matrix.of fun (i : Fin K) (j : Fin N) => T (Fin.castAdd N i) ⟨j.val, by omega⟩)
          0 G := by
      ext (i | i) (j | j)
      · simp [P, e, Matrix.fromBlocks, Matrix.one_apply, finSumFinEquiv_apply_left]
      · simp [P, e, Matrix.fromBlocks, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      · have hne : (Fin.natAdd K i : Fin (K + N)) ≠ Fin.castAdd N j := by
          intro h; have := congr_arg Fin.val h; simp at this; omega
        simp [P, e, Matrix.fromBlocks, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hne]
      · simp only [Matrix.submatrix_apply, P, e, Matrix.fromBlocks_apply₂₂,
          finSumFinEquiv_apply_right, Matrix.of_apply, Fin.val_natAdd,
          show ¬ (K + j.val < K) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, T, G]
        push_cast
        rfl
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let Q : Matrix (Fin (K + N)) (Fin (K + N)) ℚ := L * P
  have hQ_det : Q.det = G.det := by
    rw [Matrix.det_mul, hL_det, one_mul, hP_det]
  have hQ_entry : ∀ i j : Fin (K + N),
      Q i j = if j.val < K then L i j else (if i.val = j.val - K then 1 else 0) := by
    intro i j
    simp only [Q, Matrix.mul_apply, P, Matrix.of_apply]
    by_cases hj : j.val < K
    · simp only [hj, ↓reduceDIte, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      have hmul := congr_arg (fun M : Matrix (Fin (K + N)) (Fin (K + N)) ℚ =>
        M i ⟨j.val - K, by omega⟩) hLT
      simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
      rw [hmul]
      by_cases h : i.val = j.val - K
      · have he : i = ⟨j.val - K, by omega⟩ := Fin.ext h
        simp [he]
      · have hne : i ≠ ⟨j.val - K, by omega⟩ := fun he => h (congr_arg Fin.val he)
        simp [hne, h]
  let C : Matrix (Fin K) (Fin K) ℚ :=
    Matrix.of fun i j => s ((N + i : ℤ) - j)
  let e1 : Fin N ⊕ Fin K ≃ Fin (K + N) :=
    (finSumFinEquiv (m := N) (n := K)).trans (finCongr (add_comm N K))
  let e2 : Fin N ⊕ Fin K ≃ Fin (K + N) :=
    (Equiv.sumComm (Fin N) (Fin K)).trans (finSumFinEquiv (m := K) (n := N))
  have hQ_blk : Q.submatrix e1 e2 =
      Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℚ)
        (Matrix.of fun (i : Fin N) (j : Fin K) => L (e1 (Sum.inl i)) (e2 (Sum.inr j)))
        0 C := by
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, hQ_entry, e1, e2, Equiv.trans_apply, Equiv.sumComm_apply,
        Sum.swap_inl, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, show ¬ (K + j.val < K) by omega,
        ↓reduceIte, Nat.add_sub_cancel_left, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · have hval : i.val ≠ j.val := fun hv => h (Fin.ext hv)
        simp [h, hval]
    · simp only [Matrix.submatrix_apply, hQ_entry, e2, Equiv.trans_apply, Equiv.sumComm_apply,
        Sum.swap_inr, finSumFinEquiv_apply_left, Fin.val_castAdd, j.isLt, ↓reduceIte,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    · simp only [Matrix.submatrix_apply, hQ_entry, e1, e2, Equiv.trans_apply, Equiv.sumComm_apply,
        Sum.swap_inl, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
        show ¬ (K + j.val < K) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hne : N + i.val ≠ j.val := by omega
      simp [hne]
    · simp only [Matrix.submatrix_apply, hQ_entry, e1, e2, Equiv.trans_apply, Equiv.sumComm_apply,
        Sum.swap_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, j.isLt, ↓reduceIte,
        Matrix.fromBlocks_apply₂₂, L, C, Matrix.of_apply]
      push_cast
      rfl
  have hC_det : C.det = (-1 : ℚ) ^ (N * K) * G.det := by
    have hdet1 : (Q.submatrix e1 e2).det = C.det := by
      rw [hQ_blk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    let σ : Equiv.Perm (Fin (K + N)) := e1.symm.trans e2
    have hsub : Q.submatrix e1 e2 = (Q.submatrix id σ).submatrix e1 e1 := by
      ext x y; simp [σ]
    have hdet2 : (Q.submatrix e1 e2).det = (Equiv.Perm.sign σ : ℚ) * Q.det := by
      rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
    have hsign : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (N * K) := by
      let c : Fin (N + K) ≃ Fin (K + N) := finCongr (add_comm N K)
      have hconj : σ = Equiv.permCongr c (blockSwapEquiv N K) := by
        ext z
        simp only [σ, e1, e2, blockSwapEquiv, Equiv.permCongr_apply, c, Equiv.trans_apply,
          Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
        rfl
      rw [hconj, Equiv.Perm.sign_permCongr, sign_blockSwapEquiv]
    rw [← hdet1, hdet2, hQ_det]
    have hsignq : (Equiv.Perm.sign σ : ℚ) = (-1 : ℚ) ^ (N * K) := by
      exact_mod_cast hsign
    rw [hsignq]
  have hC_rev : C.submatrix id Fin.rev =
      Matrix.of (fun i j : Fin K => s ((i : ℤ) + j - M)) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, C, Matrix.of_apply, Fin.val_rev]
    congr 1
    have hj : j.val < K := j.isLt
    omega
  have hG_rev : G.submatrix id Fin.rev =
      Matrix.of (fun i j : Fin N => t ((i : ℤ) + j + M + 2)) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, G, Matrix.of_apply, Fin.val_rev]
    congr 1
    have hj : j.val < N := j.isLt
    omega
  rw [← hC_rev, ← hG_rev, det_submatrix_rev_cols C, det_submatrix_rev_cols G, hC_det]
  have hpow : (-1 : ℚ) ^ (K * (K - 1) / 2) * ((-1 : ℚ) ^ (N * K) * G.det) =
      (-1 : ℚ) ^ (N + (M + 1) * M / 2) * ((-1 : ℚ) ^ (N * (N - 1) / 2) * G.det) := by
    rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
    congr 1
    have hpar : (K * (K - 1) / 2 + N * K) % 2 =
        (N + (M + 1) * M / 2 + N * (N - 1) / 2) % 2 := by
      have h1 : K * (K - 1) / 2 + N * K = (K * (K - 1) + 2 * (N * K)) / 2 := by
        rw [Nat.add_mul_div_left _ _ (by norm_num)]
      have hM : 2 ∣ (M + 1) * M := by
        rcases Nat.even_or_odd M with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(r + r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      have hN : 2 ∣ N * (N - 1) := by
        rcases N with _ | N
        · exact ⟨0, by simp⟩
        · rcases Nat.even_or_odd N with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · exact ⟨(2 * r + 1) * r, by simp; ring⟩
          · exact ⟨(r + 1) * (2 * r + 1), by simp; ring⟩
      have h2 : N + (M + 1) * M / 2 + N * (N - 1) / 2 =
          (2 * N + (M + 1) * M + N * (N - 1)) / 2 := by
        omega
      have hNN : 2 ∣ N * (N + 1) := by
        rcases Nat.even_or_odd N with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨r * (2 * r + 1), by ring⟩
        · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
      rcases hNN with ⟨q, hq⟩
      have hdiff : K * (K - 1) + 2 * (N * K) =
          2 * N + (M + 1) * M + N * (N - 1) + 4 * (q + N * M) := by
        rcases N with _ | N
        · have hq0 : q = 0 := by omega
          subst hq0; simp [hK_def]
        · have hK1 : K - 1 = N + 1 + M := by omega
          rw [hK1, Nat.add_sub_cancel, hK_def]
          linarith [hq]
      rw [h1, h2, hdiff]
      omega
    exact neg_one_pow_eq_of_mod hpar
  exact hpow


private lemma cigler_reflection_even_zero (k m0 N : ℕ) (hN1 : 1 ≤ N) (hN2 : N < m0 + k) :
    CiglerConjecture4Even.shiftedHankel (2 * k) (1 - (k : ℤ) - m0) N = 0 := by
  unfold CiglerConjecture4Even.shiftedHankel
  apply Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩
  intro j
  simp only [Matrix.of_apply, Nat.cast_zero, zero_add]
  exact catalanPowerCoeff_neg _ _ (by omega)

private lemma cigler_reflection_even (k m0 N : ℕ) (hk : 1 ≤ k) (hm0 : 1 ≤ m0) :
    CiglerConjecture4Even.shiftedHankel (2 * k) (1 - (k : ℤ) - m0) (N + (m0 + k)) =
      (-1 : ℚ) ^ ((m0 + k) * (m0 + k - 1) / 2) *
        CiglerConjecture4Even.shiftedHankel (2 * k) ((m0 : ℤ) - ((k - 1 : ℕ) : ℤ)) N := by
  let s : ℤ → ℚ := CiglerConjecture4Even.catalanPowerCoeff (2 * k)
  let t : ℤ → ℚ := fun n =>
    if 0 ≤ n then PowerSeries.coeff n.toNat (catSeriesInv ^ (2 * k)) else 0
  have hs_neg : ∀ n < 0, s n = 0 := catalanPowerCoeff_neg (2 * k)
  have ht_neg : ∀ n < 0, t n = 0 := fun n hn => by simp [t, not_le.mpr hn]
  have hs0 : s 0 = 1 := catalanPowerCoeff_zero (2 * k) (by omega)
  have ht0 : t 0 = 1 := by
    simp only [t, le_refl, ↓reduceIte, Int.toNat_zero]
    have h := congr_arg (PowerSeries.coeff 0) (catSeries_mul_catSeriesInv)
    have hc0 : PowerSeries.coeff 0 catSeries = 1 := by simp [catSeries, catalan_zero]
    have hv0 : PowerSeries.coeff 0 catSeriesInv = 1 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h
      simp only [PowerSeries.coeff_one, ↓reduceIte, hc0, one_mul] at h
      exact h
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hv0, one_pow]
  have hconv : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), s (a : ℤ) * t ((n - a : ℕ) : ℤ) =
      if n = 0 then 1 else 0 := by
    intro n
    have hmul : catPowSeries (2 * k) * catSeriesInv ^ (2 * k) = 1 := by
      rw [catPowSeries_eq_pow, ← mul_pow, catSeries_mul_catSeriesInv, one_pow]
    have h := congr_arg (PowerSeries.coeff n) hmul
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
    have hant : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (catPowSeries (2 * k)) *
          PowerSeries.coeff p.2 (catSeriesInv ^ (2 * k)) =
        ∑ a ∈ Finset.range (n + 1),
          PowerSeries.coeff a (catPowSeries (2 * k)) *
            PowerSeries.coeff (n - a) (catSeriesInv ^ (2 * k)) :=
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (catPowSeries (2 * k)) *
          PowerSeries.coeff b (catSeriesInv ^ (2 * k))) n
    rw [hant] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro a _
    simp only [s, t, catPowSeries, PowerSeries.coeff_mk, show 2 * k ≠ 0 by omega,
      ↓reduceIte, Nat.cast_nonneg, Int.toNat_natCast]
  set M := m0 + k - 1 with hM_def
  have hM1 : M + 1 = m0 + k := by omega
  have hAW := andrews_wimp_det s t hs_neg ht_neg hs0 ht0 hconv M N
  have hLHS : CiglerConjecture4Even.shiftedHankel (2 * k) (1 - (k : ℤ) - m0) (N + (m0 + k)) =
      (Matrix.of fun i j : Fin (N + M + 1) => s ((i : ℤ) + j - M)).det := by
    unfold CiglerConjecture4Even.shiftedHankel
    have hsz : N + (m0 + k) = N + M + 1 := by omega
    rw [← Matrix.det_submatrix_equiv_self (finCongr hsz.symm)]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, finCongr_apply, Matrix.of_apply, Fin.val_cast, s]
    congr 1
    omega
  rw [hLHS, hAW]
  have hRHS : (Matrix.of fun i j : Fin N => t ((i : ℤ) + j + M + 2)).det =
      (-1 : ℚ) ^ N * CiglerConjecture4Even.shiftedHankel (2 * k) ((m0 : ℤ) - ((k - 1 : ℕ) : ℤ)) N := by
    unfold CiglerConjecture4Even.shiftedHankel
    have hmat : (Matrix.of fun i j : Fin N => t ((i : ℤ) + j + M + 2)) =
        (-1 : ℚ) • (Matrix.of fun i j : Fin N => s ((i : ℤ) + j + ((m0 : ℤ) - ((k - 1 : ℕ) : ℤ)))) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul, t]
      have hpos : (0 : ℤ) ≤ (i : ℤ) + j + M + 2 := by omega
      simp only [hpos, ↓reduceIte]
      have hto : ((i : ℤ) + j + M + 2).toNat = i.val + j.val + M + 2 := by omega
      rw [hto, catSeriesInv_pow_coeff_even k hk _ (by omega)]
      simp only [s]
      congr 2
      omega
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  rw [hRHS, ← mul_assoc, ← pow_add, hM1]
  have hpar : (N + (m0 + k) * M / 2 + N) % 2 = ((m0 + k) * (m0 + k - 1) / 2) % 2 := by
    rw [hM_def]; omega
  congr 1
  exact neg_one_pow_eq_of_mod hpar
private noncomputable def chebP : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X - 1
  | n + 2 => (Polynomial.X - 2) * chebP (n + 1) - chebP n

private lemma chebP_monic_and_deg (n : ℕ) :
    (chebP n).Monic ∧ (chebP n).natDegree = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · simp [chebP]
    · rcases n with _ | n
      · refine ⟨?_, ?_⟩
        · simp only [chebP]; exact Polynomial.monic_X_sub_C 1
        · simp only [chebP]; exact Polynomial.natDegree_X_sub_C 1
      · obtain ⟨hm1, hd1⟩ := ih (n + 1) (by omega)
        obtain ⟨hm0, hd0⟩ := ih n (by omega)
        simp only [chebP]
        have hX2m : (Polynomial.X - (2 : Polynomial ℝ)).Monic := Polynomial.monic_X_sub_C 2
        have hX2d : (Polynomial.X - (2 : Polynomial ℝ)).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C 2
        have hmulm : ((Polynomial.X - 2) * chebP (n + 1)).Monic := hX2m.mul hm1
        have hmuld : ((Polynomial.X - 2) * chebP (n + 1)).natDegree = n + 2 := by
          rw [hX2m.natDegree_mul hm1, hX2d, hd1]; omega
        have hlt : (chebP n).degree < ((Polynomial.X - 2) * chebP (n + 1)).degree := by
          rw [Polynomial.degree_eq_natDegree hm0.ne_zero,
              Polynomial.degree_eq_natDegree hmulm.ne_zero, hd0, hmuld]
          exact_mod_cast (by omega : n < n + 2)
        refine ⟨hmulm.sub_of_left hlt, ?_⟩
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hmuld]

private lemma chebP_monic (n : ℕ) : (chebP n).Monic := (chebP_monic_and_deg n).1
private lemma chebP_natDegree (n : ℕ) : (chebP n).natDegree = n := (chebP_monic_and_deg n).2

private lemma chebP_coeff (n a : ℕ) :
    (chebP n).coeff a = (-1 : ℝ) ^ (n + a) * ((n + a).choose (2 * a) : ℝ) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rcases n with _ | n
    · rcases a with _ | a
      · simp [chebP]
      · simp only [chebP, Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add]
        have h0 : (a + 1).choose (2 * (a + 1)) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        simp [h0]
    · rcases n with _ | n
      · rcases a with _ | a
        · simp [chebP]
        · rcases a with _ | a
          · simp [chebP, Polynomial.coeff_one]
          · simp only [chebP, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
            have h1 : (1 + (a + 1 + 1)).choose (2 * (a + 1 + 1)) = 0 :=
              Nat.choose_eq_zero_of_lt (by omega)
            simp [h1]
      · simp only [chebP, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_ofNat_mul]
        rcases a with _ | s
        · simp only [Polynomial.coeff_X_mul_zero, zero_sub]
          rw [ih (n + 1) (by omega) 0, ih n (by omega) 0]
          simp only [add_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
          ring
        · rw [Polynomial.coeff_X_mul, ih (n + 1) (by omega) s, ih (n + 1) (by omega) (s + 1),
              ih n (by omega) (s + 1)]
          have hp1 : (n + 2 + (s + 1)).choose (2 * (s + 1)) =
              (n + 1 + (s + 1)).choose (2 * s + 1) + (n + 1 + (s + 1)).choose (2 * (s + 1)) := by
            have e1 : n + 2 + (s + 1) = (n + 1 + (s + 1)) + 1 := by omega
            have e2 : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
            rw [e1, e2, Nat.choose_succ_succ]
          have hp2 : (n + 1 + (s + 1)).choose (2 * s + 1) =
              (n + 1 + s).choose (2 * s) + (n + 1 + s).choose (2 * s + 1) := by
            have e1 : n + 1 + (s + 1) = (n + 1 + s) + 1 := by omega
            rw [e1, Nat.choose_succ_succ]
          have hp3 : (n + 1 + (s + 1)).choose (2 * (s + 1)) =
              (n + 1 + s).choose (2 * s + 1) + (n + 1 + s).choose (2 * (s + 1)) := by
            have e1 : n + 1 + (s + 1) = (n + 1 + s) + 1 := by omega
            have e2 : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
            rw [e1, e2, Nat.choose_succ_succ]
          have hcomb : ((n + 2 + (s + 1)).choose (2 * (s + 1)) : ℝ) +
              ((n + (s + 1)).choose (2 * (s + 1)) : ℝ) =
              ((n + 1 + s).choose (2 * s) : ℝ) +
              2 * ((n + 1 + (s + 1)).choose (2 * (s + 1)) : ℝ) := by
            have e0 : n + (s + 1) = n + 1 + s := by omega
            rw [e0, hp1, hp2]
            have hp3r : ((n + 1 + (s + 1)).choose (2 * (s + 1)) : ℝ) =
                ((n + 1 + s).choose (2 * s + 1) : ℝ) + ((n + 1 + s).choose (2 * (s + 1)) : ℝ) := by
              exact_mod_cast hp3
            push_cast
            linarith
          have hs1 : (-1 : ℝ) ^ (n + 2 + (s + 1)) = (-1 : ℝ) ^ (n + 1 + s) := by
            rw [show n + 2 + (s + 1) = (n + 1 + s) + 2 by omega, pow_add]; norm_num
          have hs2 : (-1 : ℝ) ^ (n + (s + 1)) = (-1 : ℝ) ^ (n + 1 + s) := by
            congr 1; omega
          have hs3 : (-1 : ℝ) ^ (n + 1 + (s + 1)) = - ((-1 : ℝ) ^ (n + 1 + s)) := by
            rw [show n + 1 + (s + 1) = (n + 1 + s) + 1 by omega, pow_succ]; ring
          rw [hs1, hs2, hs3]
          linear_combination - ((-1 : ℝ) ^ (n + 1 + s)) * hcomb

private lemma chebP_eval_cos_sq (n : ℕ) (θ : ℝ) :
    (chebP n).eval (4 * (Real.cos θ) ^ 2) * Real.sin θ =
      Real.sin ((2 * (n : ℝ) + 1) * θ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · simp [chebP]
    · rcases n with _ | n
      · simp only [chebP, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
        have h3 : (2 * ((0 + 1 : ℕ) : ℝ) + 1) * θ = 3 * θ := by push_cast; ring
        rw [h3, Real.sin_three_mul]
        have hcs : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := Real.sin_sq θ
        have hcs3 : (Real.sin θ) ^ 3 = (1 - (Real.cos θ) ^ 2) * Real.sin θ := by
          rw [pow_succ, hcs]
        linarith
      · simp only [chebP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat]
        have h1 := ih (n + 1) (by omega)
        have h0 := ih n (by omega)
        have hcos2 : 4 * (Real.cos θ) ^ 2 - 2 = 2 * Real.cos (2 * θ) := by
          rw [Real.cos_two_mul]; ring
        have htrig : 2 * Real.cos (2 * θ) * Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) -
            Real.sin ((2 * (n : ℝ) + 1) * θ) =
            Real.sin ((2 * ((n + 2 : ℕ) : ℝ) + 1) * θ) := by
          have ha : (2 * ((n + 2 : ℕ) : ℝ) + 1) * θ =
              (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ + 2 * θ := by push_cast; ring
          have hb : (2 * (n : ℝ) + 1) * θ =
              (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ - 2 * θ := by push_cast; ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]
          ring
        calc ((4 * Real.cos θ ^ 2 - 2) * (chebP (n + 1)).eval (4 * Real.cos θ ^ 2) -
              (chebP n).eval (4 * Real.cos θ ^ 2)) * Real.sin θ
            = (4 * Real.cos θ ^ 2 - 2) *
                ((chebP (n + 1)).eval (4 * Real.cos θ ^ 2) * Real.sin θ) -
              ((chebP n).eval (4 * Real.cos θ ^ 2) * Real.sin θ) := by ring
          _ = 2 * Real.cos (2 * θ) * Real.sin ((2 * ((n + 1 : ℕ) : ℝ) + 1) * θ) -
              Real.sin ((2 * (n : ℝ) + 1) * θ) := by rw [hcos2, h1, h0]
          _ = Real.sin ((2 * ((n + 2 : ℕ) : ℝ) + 1) * θ) := htrig

private noncomputable def catFunc : Polynomial ℝ →ₗ[ℝ] ℝ :=
  { toFun := fun f => f.sum fun t c => c * (catalan t : ℝ)
    map_add' := fun f g =>
      Polynomial.sum_add_index f g _ (fun _ => by simp) (fun _ _ _ => by ring)
    map_smul' := fun r f => by
      simp only [Polynomial.sum_def, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_subset (Polynomial.support_smul r f)]
      · apply Finset.sum_congr rfl
        intro t _; simp [Polynomial.coeff_smul, mul_assoc]
      · intro t _ ht
        simp only [Polynomial.mem_support_iff, not_not] at ht
        simp [ht] }

private lemma catFunc_X_pow (t : ℕ) : catFunc (Polynomial.X ^ t) = (catalan t : ℝ) := by
  simp [catFunc, Polynomial.sum_def, Polynomial.support_X_pow]

private noncomputable def laurentW : LaurentPolynomial ℝ :=
  LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)

private noncomputable def laurentD : LaurentPolynomial ℝ :=
  LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)

private noncomputable def polyToLaurent : Polynomial ℝ →ₐ[ℝ] LaurentPolynomial ℝ :=
  Polynomial.aeval (laurentW ^ 2)

private lemma laurentT_coeff (z w : ℤ) :
    (LaurentPolynomial.T z : LaurentPolynomial ℝ).coeff w = if z = w then 1 else 0 := by
  change (AddMonoidAlgebra.single z (1 : ℝ)).coeff w = if z = w then 1 else 0
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma laurent_mul_T_coeff_zero (g : LaurentPolynomial ℝ) (z : ℤ) :
    (g * LaurentPolynomial.T z).coeff 0 = g.coeff (-z) := by
  rw [AddMonoidAlgebra.coeff_mul]
  have h1 : ∀ m₁ r₁, ((LaurentPolynomial.T z : LaurentPolynomial ℝ).coeff.sum fun m₂ r₂ =>
      if m₁ + m₂ = 0 then r₁ * r₂ else 0) = if m₁ = -z then r₁ else 0 := by
    intro m₁ r₁
    change (AddMonoidAlgebra.single z (1 : ℝ)).coeff.sum _ = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    simp only [mul_one, show (m₁ + z = 0) ↔ (m₁ = -z) by omega]
  simp_rw [h1]
  rw [Finsupp.sum_ite_eq']
  by_cases h : -z ∈ g.coeff.support
  · simp [h]
  · simp only [h, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp h).symm

private lemma laurentW_pow_coeff (m : ℕ) (z : ℤ) :
    (laurentW ^ m).coeff z =
      ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * if ((m : ℤ) - 2 * j) = z then 1 else 0) := by
  unfold laurentW
  rw [add_pow, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have h1 : ∑ x ∈ Finset.range (m + 1),
      (LaurentPolynomial.T (1 : ℤ) ^ x * LaurentPolynomial.T (-1 : ℤ) ^ (m - x) *
        (m.choose x : LaurentPolynomial ℝ)).coeff z =
      ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * if (2 * (j : ℤ) - m) = z then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    have hpow : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) ^ j *
        (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℝ) ^ (m - j) =
        LaurentPolynomial.T (2 * (j : ℤ) - m) := by
      rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      congr 1; omega
    rw [hpow, mul_comm]
    have hsm : ((m.choose j : LaurentPolynomial ℝ) * LaurentPolynomial.T (2 * (j : ℤ) - m)) =
        (m.choose j : ℝ) • LaurentPolynomial.T (2 * (j : ℤ) - m) := by
      rw [Algebra.smul_def]; rfl
    rw [hsm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, laurentT_coeff]
  rw [h1]
  rw [← Finset.sum_range_reflect
    (fun j => (m.choose j : ℝ) * if (2 * (j : ℤ) - m) = z then 1 else 0) (m + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  have hle : j ≤ m := by omega
  have hsub : m + 1 - 1 - j = m - j := by omega
  rw [hsub, Nat.choose_symm hle]
  have heq : 2 * ((m - j : ℕ) : ℤ) - (m : ℤ) = (m : ℤ) - 2 * (j : ℤ) := by omega
  rw [heq]

private lemma laurentW_even_pow_coeff (m : ℕ) (k : ℤ) :
    (laurentW ^ (2 * m)).coeff (2 * k) =
      if 0 ≤ (m : ℤ) - k ∧ (m : ℤ) - k ≤ 2 * m then
        ((2 * m).choose ((m : ℤ) - k).toNat : ℝ)
      else 0 := by
  rw [laurentW_pow_coeff (2 * m) (2 * k)]
  by_cases hk : 0 ≤ (m : ℤ) - k ∧ (m : ℤ) - k ≤ 2 * m
  · simp only [hk, and_self, ↓reduceIte]
    set j0 := ((m : ℤ) - k).toNat
    have hj0_mem : j0 ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single j0]
    · have heq : 2 * (m : ℤ) - 2 * (j0 : ℤ) = 2 * k := by omega
      simp [heq]
    · intro j _ hne
      have hne' : 2 * (m : ℤ) - 2 * (j : ℤ) ≠ 2 * k := by omega
      simp [hne']
    · intro h; exact absurd hj0_mem h
  · simp only [hk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_range] at hj
    have hne : 2 * (m : ℤ) - 2 * (j : ℤ) ≠ 2 * k := by omega
    simp [hne]

private lemma catFunc_eq_laurent_coeff (f : Polynomial ℝ) :
    catFunc f = - (1 / 2 : ℝ) * (polyToLaurent f * laurentD ^ 2).coeff 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    linarith
  | monomial t c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul,
        smul_mul_assoc, catFunc_X_pow, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul]
    have hbase : (catalan t : ℝ) = - (1 / 2 : ℝ) *
        (polyToLaurent (Polynomial.X ^ t) * laurentD ^ 2).coeff 0 := by
      have hD2 : laurentD ^ 2 =
          LaurentPolynomial.T 2 - (2 : ℝ) • LaurentPolynomial.T 0 + LaurentPolynomial.T (-2) := by
        unfold laurentD
        have h2 : (2 : ℝ) • (LaurentPolynomial.T (0 : ℤ) : LaurentPolynomial ℝ) =
            (2 : LaurentPolynomial ℝ) := by
          rw [LaurentPolynomial.T_zero, Algebra.smul_def, mul_one]; rfl
        rw [h2]
        have h11 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T 1 =
            LaurentPolynomial.T 2 := by rw [← LaurentPolynomial.T_add]; norm_num
        have h1m : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) =
            1 := by rw [← LaurentPolynomial.T_add]; simp
        have hmm : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) =
            LaurentPolynomial.T (-2) := by rw [← LaurentPolynomial.T_add]; norm_num
        linear_combination h11 - 2 * h1m + hmm
      have hphi : polyToLaurent (Polynomial.X ^ t) = laurentW ^ (2 * t) := by
        simp [polyToLaurent, ← pow_mul, mul_comm]
      rw [hphi, hD2, mul_add, mul_sub, mul_smul_comm]
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_smul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply,
        smul_eq_mul, laurent_mul_T_coeff_zero]
      have hneg0 : -(0 : ℤ) = 0 := by norm_num
      have hnegm2 : -(-2 : ℤ) = 2 := by norm_num
      rw [hneg0, hnegm2]
      have hc0 := laurentW_even_pow_coeff t 0
      have hc1 := laurentW_even_pow_coeff t 1
      have hcm1 := laurentW_even_pow_coeff t (-1)
      simp only [mul_zero, sub_zero, mul_one, mul_neg, sub_neg_eq_add] at hc0 hc1 hcm1
      rw [hc0, hc1, hcm1]
      have hcat : (catalan t : ℝ) = ((2 * t).choose t : ℝ) -
          if t = 0 then 0 else ((2 * t).choose (t - 1) : ℝ) := by
        have hq := catalanPowerCoeff_eq_choose_sub 1 (by omega) t
        rw [catalanPowerCoeff_one] at hq
        have hq' : (catalan t : ℝ) =
            (((2 * t + 1 - 1).choose t : ℚ) -
              if t = 0 then 0 else ((2 * t + 1 - 1).choose (t - 1) : ℚ) : ℚ) := by
          exact_mod_cast hq
        rw [hq']
        rcases t with _ | t <;> simp
      rw [hcat]
      rcases t with _ | t
      · norm_num
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hc_pos1 : (0 : ℤ) ≤ ((t + 1 : ℕ) : ℤ) + 1 ∧
            ((t + 1 : ℕ) : ℤ) + 1 ≤ 2 * ((t + 1 : ℕ) : ℤ) := by omega
        have hc_pos2 : (0 : ℤ) ≤ ((t + 1 : ℕ) : ℤ) - 1 ∧
            ((t + 1 : ℕ) : ℤ) - 1 ≤ 2 * ((t + 1 : ℕ) : ℤ) := by omega
        have hc_pos0 : (0 : ℤ) ≤ ((t + 1 : ℕ) : ℤ) ∧
            ((t + 1 : ℕ) : ℤ) ≤ 2 * ((t + 1 : ℕ) : ℤ) := by omega
        simp only [hc_pos1, hc_pos2, hc_pos0, and_self, ↓reduceIte]
        have hto1 : (((t + 1 : ℕ) : ℤ) + 1).toNat = t + 2 := by omega
        have hto2 : (((t + 1 : ℕ) : ℤ) - 1).toNat = t := by omega
        have hto0 : (((t + 1 : ℕ) : ℤ)).toNat = t + 1 := by omega
        rw [hto1, hto2, hto0]
        have hsym : (2 * (t + 1)).choose (t + 2) = (2 * (t + 1)).choose t := by
          rw [← Nat.choose_symm (by omega : t + 2 ≤ 2 * (t + 1))]
          congr 1; omega
        rw [hsym]
        ring
    rw [hbase]; ring

private lemma polyToLaurent_chebP (n : ℕ) :
    polyToLaurent (chebP n) * laurentD =
      LaurentPolynomial.T (2 * (n : ℤ) + 1) - LaurentPolynomial.T (-(2 * (n : ℤ) + 1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · simp [chebP, laurentD]
    · rcases n with _ | n
      · simp only [chebP, map_sub, map_one, polyToLaurent, Polynomial.aeval_X, laurentW, laurentD]
        have h1 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T 1 =
            LaurentPolynomial.T 2 := by rw [← LaurentPolynomial.T_add]; norm_num
        have h2 : (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T 1 =
            LaurentPolynomial.T 3 := by rw [← LaurentPolynomial.T_add]; norm_num
        have h3 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) =
            1 := by rw [← LaurentPolynomial.T_add]; simp
        have h4 : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) =
            LaurentPolynomial.T (-2) := by rw [← LaurentPolynomial.T_add]; norm_num
        have h5 : (LaurentPolynomial.T (-2 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) =
            LaurentPolynomial.T (-3) := by rw [← LaurentPolynomial.T_add]; norm_num
        have h6 : (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) =
            LaurentPolynomial.T 1 := by rw [← LaurentPolynomial.T_add]; norm_num
        have h7 : (LaurentPolynomial.T (-2 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T 1 =
            LaurentPolynomial.T (-1) := by rw [← LaurentPolynomial.T_add]; norm_num
        have e3 : (2 * ((0 + 1 : ℕ) : ℤ) + 1) = 3 := by norm_num
        rw [e3]
        linear_combination (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) * (h1 + 2 * h3 + h4) +
          h2 - h6 + h7 - h5
      · simp only [chebP, map_sub, map_mul, map_ofNat]
        have hX2 : polyToLaurent Polynomial.X - 2 =
            LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) := by
          simp only [polyToLaurent, Polynomial.aeval_X, laurentW]
          have h1 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T 1 =
              LaurentPolynomial.T 2 := by rw [← LaurentPolynomial.T_add]; norm_num
          have h3 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) =
              1 := by rw [← LaurentPolynomial.T_add]; simp
          have h4 : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℝ) * LaurentPolynomial.T (-1) =
              LaurentPolynomial.T (-2) := by rw [← LaurentPolynomial.T_add]; norm_num
          linear_combination h1 + 2 * h3 + h4
        rw [sub_mul, mul_assoc, hX2, ih (n + 1) (by omega), ih n (by omega)]
        have hmul : ∀ a b : ℤ,
            (LaurentPolynomial.T a : LaurentPolynomial ℝ) * LaurentPolynomial.T b =
              LaurentPolynomial.T (a + b) := fun a b => (LaurentPolynomial.T_add a b).symm
        rw [add_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul]
        have e1 : (2 : ℤ) + (2 * ((n + 1 : ℕ) : ℤ) + 1) = 2 * ((n + 2 : ℕ) : ℤ) + 1 := by omega
        have e2 : (2 : ℤ) + -(2 * ((n + 1 : ℕ) : ℤ) + 1) = -(2 * (n : ℤ) + 1) := by omega
        have e3 : (-2 : ℤ) + (2 * ((n + 1 : ℕ) : ℤ) + 1) = 2 * (n : ℤ) + 1 := by omega
        have e4 : (-2 : ℤ) + -(2 * ((n + 1 : ℕ) : ℤ) + 1) = -(2 * ((n + 2 : ℕ) : ℤ) + 1) := by omega
        rw [e1, e2, e3, e4]
        ring

private lemma catFunc_chebP_orthonormal (a b : ℕ) :
    catFunc (chebP a * chebP b) = if a = b then 1 else 0 := by
  rw [catFunc_eq_laurent_coeff, map_mul]
  have hprod : polyToLaurent (chebP a) * polyToLaurent (chebP b) * laurentD ^ 2 =
      (polyToLaurent (chebP a) * laurentD) * (polyToLaurent (chebP b) * laurentD) := by ring
  rw [hprod, polyToLaurent_chebP, polyToLaurent_chebP]
  have hmul : ∀ x y : ℤ,
      (LaurentPolynomial.T x : LaurentPolynomial ℝ) * LaurentPolynomial.T y =
        LaurentPolynomial.T (x + y) := fun x y => (LaurentPolynomial.T_add x y).symm
  rw [sub_mul, mul_sub, mul_sub, hmul, hmul, hmul, hmul]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, laurentT_coeff]
  have h1 : (2 * (a : ℤ) + 1) + (2 * (b : ℤ) + 1) ≠ 0 := by omega
  have h4 : -(2 * (a : ℤ) + 1) + -(2 * (b : ℤ) + 1) ≠ 0 := by omega
  simp only [h1, h4, ↓reduceIte]
  by_cases hab : a = b
  · subst hab; norm_num
  · have h2 : 2 * (a : ℤ) + -(2 * (b : ℤ)) ≠ 0 := by omega
    have h3 : (-1 : ℤ) + -(2 * (a : ℤ)) + (2 * (b : ℤ) + 1) ≠ 0 := by omega
    simp [hab, h2, h3]

private lemma catFunc_X_pow_mul_chebP_eq_zero {u k : ℕ} (h : u < k) :
    catFunc (Polynomial.X ^ u * chebP k) = 0 := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    have hdiff_deg : (Polynomial.X ^ u - chebP u).natDegree < u ∨ Polynomial.X ^ u - chebP u = 0 := by
      by_cases hz : Polynomial.X ^ u - chebP u = 0
      · exact Or.inr hz
      · left
        have hd1 : (Polynomial.X ^ u : Polynomial ℝ).natDegree = u := Polynomial.natDegree_X_pow u
        have hd2 : (chebP u).natDegree = u := chebP_natDegree u
        have hlc : (Polynomial.X ^ u : Polynomial ℝ).coeff u = (chebP u).coeff u := by
          have hm := (chebP_monic u).leadingCoeff
          rw [Polynomial.leadingCoeff, chebP_natDegree] at hm
          rw [Polynomial.coeff_X_pow_self, hm]
        have hle : (Polynomial.X ^ u - chebP u).natDegree ≤ u := by
          calc (Polynomial.X ^ u - chebP u).natDegree
              ≤ max (Polynomial.X ^ u : Polynomial ℝ).natDegree (chebP u).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ = u := by rw [hd1, hd2, max_self]
        have hne : (Polynomial.X ^ u - chebP u).natDegree ≠ u := by
          intro heq
          have h0 : (Polynomial.X ^ u - chebP u).coeff u = 0 := by
            rw [Polynomial.coeff_sub, hlc, sub_self]
          have hnz : (Polynomial.X ^ u - chebP u).coeff (Polynomial.X ^ u - chebP u).natDegree ≠ 0 :=
            Polynomial.leadingCoeff_ne_zero.mpr hz
          rw [heq] at hnz
          exact hnz h0
        omega
    have hsplit : Polynomial.X ^ u = chebP u + (Polynomial.X ^ u - chebP u) := by ring
    have hne_uk : u ≠ k := by omega
    rw [hsplit, add_mul, map_add, catFunc_chebP_orthonormal]
    simp only [hne_uk, ↓reduceIte, zero_add]
    rcases hdiff_deg with hlt | hz
    · set g := Polynomial.X ^ u - chebP u
      rw [g.as_sum_range_C_mul_X_pow, Finset.sum_mul, map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [← Polynomial.smul_eq_C_mul, smul_mul_assoc, map_smul, smul_eq_mul]
      rw [ih j (by omega) (by omega), mul_zero]
    · rw [hz, zero_mul, map_zero]


private noncomputable def chebEven (k : ℕ) : Polynomial ℝ :=
  chebP k + chebP (k - 1)

private lemma chebEven_monic (k : ℕ) (hk : 1 ≤ k) : (chebEven k).Monic := by
  unfold chebEven
  apply (chebP_monic k).add_of_left
  rw [Polynomial.degree_eq_natDegree (chebP_monic (k - 1)).ne_zero,
      Polynomial.degree_eq_natDegree (chebP_monic k).ne_zero,
      chebP_natDegree, chebP_natDegree]
  exact_mod_cast (by omega : k - 1 < k)

private lemma chebEven_natDegree (k : ℕ) (hk : 1 ≤ k) : (chebEven k).natDegree = k := by
  unfold chebEven
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact chebP_natDegree k
  · rw [chebP_natDegree, chebP_natDegree]; omega

private lemma chebEven_coeff_zero (k : ℕ) (hk : 1 ≤ k) : (chebEven k).coeff 0 = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    unfold chebEven
    rw [Polynomial.coeff_add, chebP_coeff, chebP_coeff]
    simp only [Nat.add_zero, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.add_sub_cancel, pow_succ]
    ring

private lemma catFunc_even_catalan_weight (k : ℕ) (hk : 1 ≤ k) (t : ℤ)
    (ht : -((k - 1 : ℕ) : ℤ) ≤ t) :
    catFunc (Polynomial.X ^ (t + ((k - 1 : ℕ) : ℤ)).toNat * chebEven k) =
      (CiglerConjecture4Even.catalanPowerCoeff (2 * k) t : ℝ) := by
  by_cases hneg : t < 0
  · rw [catalanPowerCoeff_neg _ _ hneg, Rat.cast_zero]
    unfold chebEven
    rw [mul_add, map_add,
        catFunc_X_pow_mul_chebP_eq_zero (by omega),
        catFunc_X_pow_mul_chebP_eq_zero (by omega), add_zero]
  · push Not at hneg
    set u := t.toNat with hu_def
    have ht_eq : t = (u : ℤ) := by omega
    have htk : (t + ((k - 1 : ℕ) : ℤ)).toNat = u + (k - 1) := by omega
    rw [htk, ht_eq]
    rw [catFunc_eq_laurent_coeff, map_mul]
    have hphiX : polyToLaurent (Polynomial.X ^ (u + (k - 1))) = laurentW ^ (2 * (u + (k - 1))) := by
      simp [polyToLaurent, ← pow_mul, mul_comm]
    rw [hphiX]
    have hprod : laurentW ^ (2 * (u + (k - 1))) * polyToLaurent (chebEven k) * laurentD ^ 2 =
        laurentW ^ (2 * (u + (k - 1))) * ((polyToLaurent (chebEven k) * laurentD) * laurentD) := by
      ring
    rw [hprod]
    have hchebL : polyToLaurent (chebEven k) * laurentD =
        (LaurentPolynomial.T (2 * (k : ℤ) + 1) : LaurentPolynomial ℝ) -
        LaurentPolynomial.T (-(2 * (k : ℤ) + 1)) +
        (LaurentPolynomial.T (2 * ((k - 1 : ℕ) : ℤ) + 1) -
        LaurentPolynomial.T (-(2 * ((k - 1 : ℕ) : ℤ) + 1))) := by
      unfold chebEven
      rw [map_add, add_mul, polyToLaurent_chebP, polyToLaurent_chebP]
    rw [hchebL]
    unfold laurentD
    have hmul : ∀ x y : ℤ,
        (LaurentPolynomial.T x : LaurentPolynomial ℝ) * LaurentPolynomial.T y =
          LaurentPolynomial.T (x + y) := fun x y => (LaurentPolynomial.T_add x y).symm
    have hexp : (((LaurentPolynomial.T (2 * (k : ℤ) + 1) : LaurentPolynomial ℝ) -
        LaurentPolynomial.T (-(2 * (k : ℤ) + 1))) +
        ((LaurentPolynomial.T (2 * ((k - 1 : ℕ) : ℤ) + 1) : LaurentPolynomial ℝ) -
        LaurentPolynomial.T (-(2 * ((k - 1 : ℕ) : ℤ) + 1)))) *
        (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) =
        LaurentPolynomial.T (2 * ((k + 1 : ℕ) : ℤ)) - LaurentPolynomial.T (2 * ((k - 1 : ℕ) : ℤ)) -
        (LaurentPolynomial.T (2 * (-((k - 1 : ℕ) : ℤ))) - LaurentPolynomial.T (2 * (-((k + 1 : ℕ) : ℤ)))) := by
      rw [add_mul, sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub,
          hmul, hmul, hmul, hmul, hmul, hmul, hmul, hmul]
      have e1 : (2 * (k : ℤ) + 1) + 1 = 2 * ((k + 1 : ℕ) : ℤ) := by omega
      have e2 : (2 * (k : ℤ) + 1) + (-1) = 2 * (k : ℤ) := by omega
      have e3 : -(2 * (k : ℤ) + 1) + 1 = -(2 * (k : ℤ)) := by omega
      have e4 : -(2 * (k : ℤ) + 1) + (-1) = 2 * (-((k + 1 : ℕ) : ℤ)) := by omega
      have e5 : (2 * ((k - 1 : ℕ) : ℤ) + 1) + 1 = 2 * (k : ℤ) := by omega
      have e6 : (2 * ((k - 1 : ℕ) : ℤ) + 1) + (-1) = 2 * ((k - 1 : ℕ) : ℤ) := by omega
      have e7 : -(2 * ((k - 1 : ℕ) : ℤ) + 1) + 1 = 2 * (-((k - 1 : ℕ) : ℤ)) := by omega
      have e8 : -(2 * ((k - 1 : ℕ) : ℤ) + 1) + (-1) = -(2 * (k : ℤ)) := by omega
      rw [e1, e2, e3, e4, e5, e6, e7, e8]
      abel
    have hexp2 : laurentW ^ (2 * (u + (k - 1))) *
        ((LaurentPolynomial.T (2 * ((k + 1 : ℕ) : ℤ)) : LaurentPolynomial ℝ) -
         LaurentPolynomial.T (2 * ((k - 1 : ℕ) : ℤ)) -
        (LaurentPolynomial.T (2 * (-((k - 1 : ℕ) : ℤ))) -
         LaurentPolynomial.T (2 * (-((k + 1 : ℕ) : ℤ))))) =
        (laurentW ^ (2 * (u + (k - 1))) * LaurentPolynomial.T (2 * ((k + 1 : ℕ) : ℤ)) -
         laurentW ^ (2 * (u + (k - 1))) * LaurentPolynomial.T (2 * ((k - 1 : ℕ) : ℤ))) -
        (laurentW ^ (2 * (u + (k - 1))) * LaurentPolynomial.T (2 * (-((k - 1 : ℕ) : ℤ))) -
         laurentW ^ (2 * (u + (k - 1))) * LaurentPolynomial.T (2 * (-((k + 1 : ℕ) : ℤ)))) := by
      ring
    rw [hexp, hexp2]
    simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, laurent_mul_T_coeff_zero]
    have n1 : -(2 * ((k + 1 : ℕ) : ℤ)) = 2 * (-((k + 1 : ℕ) : ℤ)) := by ring
    have n2 : -(2 * ((k - 1 : ℕ) : ℤ)) = 2 * (-((k - 1 : ℕ) : ℤ)) := by ring
    have n3 : -(2 * (-((k - 1 : ℕ) : ℤ))) = 2 * ((k - 1 : ℕ) : ℤ) := by ring
    have n4 : -(2 * (-((k + 1 : ℕ) : ℤ))) = 2 * ((k + 1 : ℕ) : ℤ) := by ring
    rw [n1, n2, n3, n4, laurentW_even_pow_coeff, laurentW_even_pow_coeff,
        laurentW_even_pow_coeff, laurentW_even_pow_coeff]
    have hq := catalanPowerCoeff_eq_choose_sub (2 * k) (by omega) u
    have hqr : (CiglerConjecture4Even.catalanPowerCoeff (2 * k) (u : ℤ) : ℝ) =
        ((2 * u + 2 * k - 1).choose u : ℝ) -
          if u = 0 then 0 else ((2 * u + 2 * k - 1).choose (u - 1) : ℝ) := by
      have : ((CiglerConjecture4Even.catalanPowerCoeff (2 * k) (u : ℤ) : ℚ) : ℝ) =
          ((((2 * u + 2 * k - 1).choose u : ℚ) -
            if u = 0 then 0 else ((2 * u + 2 * k - 1).choose (u - 1) : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hq
      rw [this]
      rcases u with _ | u <;> simp
    rw [hqr]
    set m := u + (k - 1) with hm_def
    have h2m1 : 2 * u + 2 * k - 1 = 2 * m + 1 := by omega
    rw [h2m1]
    have hok2 : 0 ≤ (m : ℤ) - (-((k - 1 : ℕ) : ℤ)) ∧
        (m : ℤ) - (-((k - 1 : ℕ) : ℤ)) ≤ 2 * (m : ℤ) := by omega
    have hok3 : 0 ≤ (m : ℤ) - ((k - 1 : ℕ) : ℤ) ∧
        (m : ℤ) - ((k - 1 : ℕ) : ℤ) ≤ 2 * (m : ℤ) := by omega
    simp only [hok2, hok3, and_self, ↓reduceIte]
    have hidx3 : ((m : ℤ) - ((k - 1 : ℕ) : ℤ)).toNat = u := by omega
    have hidx2 : ((m : ℤ) - (-((k - 1 : ℕ) : ℤ))).toNat = 2 * m - u := by omega
    rw [hidx3, hidx2, Nat.choose_symm (by omega : u ≤ 2 * m)]
    rcases u with _ | u
    · have hbad1 : ¬ (0 ≤ (m : ℤ) - (-((k + 1 : ℕ) : ℤ)) ∧
          (m : ℤ) - (-((k + 1 : ℕ) : ℤ)) ≤ 2 * (m : ℤ)) := by omega
      have hbad4 : ¬ (0 ≤ (m : ℤ) - ((k + 1 : ℕ) : ℤ) ∧
          (m : ℤ) - ((k + 1 : ℕ) : ℤ) ≤ 2 * (m : ℤ)) := by omega
      simp only [hbad1, hbad4, ↓reduceIte]
      simp only [Nat.choose_zero_right, Nat.cast_one, sub_zero]
      ring
    · rcases u with _ | u
      · have hbad1 : ¬ (0 ≤ (m : ℤ) - (-((k + 1 : ℕ) : ℤ)) ∧
            (m : ℤ) - (-((k + 1 : ℕ) : ℤ)) ≤ 2 * (m : ℤ)) := by omega
        have hbad4 : ¬ (0 ≤ (m : ℤ) - ((k + 1 : ℕ) : ℤ) ∧
            (m : ℤ) - ((k + 1 : ℕ) : ℤ) ≤ 2 * (m : ℤ)) := by omega
        simp only [hbad1, hbad4, ↓reduceIte]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.sub_self,
          Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
        push_cast
        ring
      · have hok1 : 0 ≤ (m : ℤ) - (-((k + 1 : ℕ) : ℤ)) ∧
            (m : ℤ) - (-((k + 1 : ℕ) : ℤ)) ≤ 2 * (m : ℤ) := by omega
        have hok4 : 0 ≤ (m : ℤ) - ((k + 1 : ℕ) : ℤ) ∧
            (m : ℤ) - ((k + 1 : ℕ) : ℤ) ≤ 2 * (m : ℤ) := by omega
        simp only [hok1, hok4, and_self, ↓reduceIte]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hidx4 : ((m : ℤ) - ((k + 1 : ℕ) : ℤ)).toNat = u := by omega
        have hidx1 : ((m : ℤ) - (-((k + 1 : ℕ) : ℤ))).toNat = 2 * m - u := by omega
        rw [hidx4, hidx1, Nat.choose_symm (by omega : u ≤ 2 * m)]
        have hp1 : (2 * m + 1).choose (u + 2) = (2 * m).choose (u + 1) + (2 * m).choose (u + 2) :=
          Nat.choose_succ_succ (2 * m) (u + 1)
        have hp2 : (2 * m + 1).choose (u + 1) = (2 * m).choose u + (2 * m).choose (u + 1) :=
          Nat.choose_succ_succ (2 * m) u
        have hp1r : ((2 * m + 1).choose (u + 2) : ℝ) =
            ((2 * m).choose (u + 1) : ℝ) + ((2 * m).choose (u + 2) : ℝ) := by exact_mod_cast hp1
        have hp2r : ((2 * m + 1).choose (u + 1) : ℝ) =
            ((2 * m).choose u : ℝ) + ((2 * m).choose (u + 1) : ℝ) := by exact_mod_cast hp2
        rw [hp1r, hp2r]
        ring

private noncomputable def chebThetaEven (k : ℕ) (ℓ : Fin (k - 1)) : ℝ :=
  ((ℓ.val + 1 : ℕ) : ℝ) * Real.pi / ((2 * k : ℕ) : ℝ)

private noncomputable def chebRootEven (k : ℕ) (ℓ : Fin (k - 1)) : ℝ :=
  4 * (Real.cos (chebThetaEven k ℓ)) ^ 2

private lemma chebThetaEven_pos (k : ℕ) (hk : 1 ≤ k) (ℓ : Fin (k - 1)) :
    0 < chebThetaEven k ℓ := by
  unfold chebThetaEven
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  positivity

private lemma chebThetaEven_lt_pi_div_two (k : ℕ) (hk : 1 ≤ k) (ℓ : Fin (k - 1)) :
    chebThetaEven k ℓ < Real.pi / 2 := by
  unfold chebThetaEven
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  have hℓ : (ℓ.val + 1 : ℕ) * 2 < 2 * k := by have := ℓ.isLt; omega
  have hℓr : (((ℓ.val + 1 : ℕ) : ℝ) * 2) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast hℓ
  nlinarith

private lemma chebRootEven_pos (k : ℕ) (hk : 1 ≤ k) (ℓ : Fin (k - 1)) :
    0 < chebRootEven k ℓ := by
  unfold chebRootEven
  have hcos : 0 < Real.cos (chebThetaEven k ℓ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [chebThetaEven_pos k hk ℓ, Real.pi_pos],
      chebThetaEven_lt_pi_div_two k hk ℓ⟩
  positivity

private lemma chebRootEven_strictAnti (k : ℕ) (hk : 1 ≤ k) : StrictAnti (chebRootEven k) := by
  intro a b hab
  unfold chebRootEven
  have hta : chebThetaEven k a < chebThetaEven k b := by
    unfold chebThetaEven
    have hpi : 0 < Real.pi := Real.pi_pos
    have hden : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
    apply div_lt_div_of_pos_right _ hden
    have hab' : ((a.val + 1 : ℕ) : ℝ) < ((b.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_lt_add_right hab 1
    exact mul_lt_mul_of_pos_right hab' hpi
  have hcos_lt : Real.cos (chebThetaEven k b) < Real.cos (chebThetaEven k a) :=
    Real.strictAntiOn_cos ⟨le_of_lt (chebThetaEven_pos k hk a),
        by linarith [chebThetaEven_lt_pi_div_two k hk a, Real.pi_pos]⟩
      ⟨le_of_lt (chebThetaEven_pos k hk b),
        by linarith [chebThetaEven_lt_pi_div_two k hk b, Real.pi_pos]⟩ hta
  have hcos_b : 0 < Real.cos (chebThetaEven k b) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [chebThetaEven_pos k hk b, Real.pi_pos],
      chebThetaEven_lt_pi_div_two k hk b⟩
  nlinarith

private lemma chebEven_eval_chebRootEven (k : ℕ) (hk : 1 ≤ k) (ℓ : Fin (k - 1)) :
    (chebEven k).eval (chebRootEven k ℓ) = 0 := by
  set θ := chebThetaEven k ℓ
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (chebThetaEven_pos k hk ℓ)
      (by linarith [chebThetaEven_lt_pi_div_two k hk ℓ, Real.pi_pos])
  have h1 := chebP_eval_cos_sq k θ
  have h2 := chebP_eval_cos_sq (k - 1) θ
  have hsum : (chebEven k).eval (chebRootEven k ℓ) * Real.sin θ =
      Real.sin ((2 * (k : ℝ) + 1) * θ) + Real.sin ((2 * ((k - 1 : ℕ) : ℝ) + 1) * θ) := by
    unfold chebEven chebRootEven
    rw [Polynomial.eval_add, add_mul, h1, h2]
  have htrig : Real.sin ((2 * (k : ℝ) + 1) * θ) + Real.sin ((2 * ((k - 1 : ℕ) : ℝ) + 1) * θ) =
      2 * Real.sin (2 * (k : ℝ) * θ) * Real.cos θ := by
    have hk1 : (2 * ((k - 1 : ℕ) : ℝ) + 1) * θ = 2 * (k : ℝ) * θ - θ := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rw [this]; ring
    have hk2 : (2 * (k : ℝ) + 1) * θ = 2 * (k : ℝ) * θ + θ := by ring
    rw [hk1, hk2, Real.sin_add, Real.sin_sub]
    ring
  have harg : 2 * (k : ℝ) * θ = ((ℓ.val + 1 : ℕ) : ℝ) * Real.pi := by
    simp only [θ, chebThetaEven]
    have hden : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
    rw [heq]
    field_simp [hden]
  rw [htrig, harg, Real.sin_nat_mul_pi, mul_zero, zero_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right (ne_of_gt hsin_pos)

private noncomputable def evalFuncEven (k s' : ℕ) (a : Fin ((s' + 1) + (k - 1))) :
    Polynomial ℝ →ₗ[ℝ] ℝ :=
  if h : a.val < s' + 1 then
    Polynomial.lcoeff ℝ a.val
  else
    Polynomial.aeval (chebRootEven k ⟨a.val - (s' + 1), by omega⟩) |>.toLinearMap

private noncomputable def confVandermondeEven (k s' : ℕ) :
    Matrix (Fin ((s' + 1) + (k - 1))) (Fin ((s' + 1) + (k - 1))) ℝ :=
  Matrix.of fun a b => evalFuncEven k s' a (Polynomial.X ^ b.val)

private lemma confVandermondeEven_det_ne_zero (k s' : ℕ) (hk : 1 ≤ k) :
    (confVandermondeEven k s').det ≠ 0 := by
  let e : Fin (s' + 1) ⊕ Fin (k - 1) ≃ Fin ((s' + 1) + (k - 1)) := finSumFinEquiv
  rw [← Matrix.det_submatrix_equiv_self e]
  let B : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ :=
    Matrix.of fun ℓ b => (chebRootEven k ℓ) ^ ((s' + 1) + b.val)
  have hblk : (confVandermondeEven k s').submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin (s' + 1)) (Fin (s' + 1)) ℝ) 0
        (Matrix.of fun (ℓ : Fin (k - 1)) (b : Fin (s' + 1)) => (chebRootEven k ℓ) ^ b.val) B := by
    ext (a | ℓ) (b | b)
    · simp only [Matrix.submatrix_apply, confVandermondeEven, Matrix.of_apply, e,
        finSumFinEquiv_apply_left, evalFuncEven, Fin.val_castAdd, a.isLt, ↓reduceDIte,
        Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply]
      by_cases h : a = b
      · subst h; simp
      · have hval : a.val ≠ b.val := fun hv => h (Fin.ext hv)
        simp [h, hval]
    · simp only [Matrix.submatrix_apply, confVandermondeEven, Matrix.of_apply, e,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, evalFuncEven, Fin.val_castAdd,
        Fin.val_natAdd, a.isLt, ↓reduceDIte, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hne : a.val ≠ (s' + 1) + b.val := by omega
      simp [hne]
    · simp only [Matrix.submatrix_apply, confVandermondeEven, Matrix.of_apply, e,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, evalFuncEven, Fin.val_castAdd,
        Fin.val_natAdd, show ¬ ((s' + 1) + ℓ.val < s' + 1) by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left, AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X,
        Matrix.fromBlocks_apply₂₁]
    · simp only [Matrix.submatrix_apply, confVandermondeEven, Matrix.of_apply, e,
        finSumFinEquiv_apply_right, evalFuncEven, Fin.val_natAdd,
        show ¬ ((s' + 1) + ℓ.val < s' + 1) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
        AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X, Matrix.fromBlocks_apply₂₂, B]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hB : B = Matrix.diagonal (fun ℓ : Fin (k - 1) => (chebRootEven k ℓ) ^ (s' + 1)) *
      Matrix.vandermonde (chebRootEven k) := by
    ext ℓ b
    simp [B, Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_add]
  rw [hB, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro ℓ _
    exact pow_ne_zero (s' + 1) (ne_of_gt (chebRootEven_pos k hk ℓ))
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    simp only [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (ne_of_lt (chebRootEven_strictAnti k hk hj))

private lemma christoffel_det_even (k s' N : ℕ) (hk : 1 ≤ k) :
    (CiglerConjecture4Even.shiftedHankel (2 * k) ((s' : ℤ) - ((k - 1 : ℕ) : ℤ)) N : ℝ) *
      (confVandermondeEven k s').det =
    (-1 : ℝ) ^ (N * ((s' + 1) + (k - 1))) *
      (Matrix.of fun (a b : Fin ((s' + 1) + (k - 1))) =>
        evalFuncEven k s' a (chebP (N + b.val))).det := by
  set d := (s' + 1) + (k - 1) with hd_def
  let Q : Polynomial ℝ := Polynomial.X ^ s' * chebEven k
  have hQ_monic : Q.Monic := (Polynomial.monic_X_pow s').mul (chebEven_monic k hk)
  have hQ_deg : Q.natDegree = d := by
    rw [(Polynomial.monic_X_pow s').natDegree_mul (chebEven_monic k hk),
        Polynomial.natDegree_X_pow, chebEven_natDegree k hk]
    omega
  let M_eval : (Fin (N + d) → Polynomial ℝ) → Matrix (Fin (N + d)) (Fin (N + d)) ℝ :=
    fun B => Matrix.of fun r c =>
      if h : r.val < N then catFunc (chebP r.val * B c)
      else evalFuncEven k s' ⟨r.val - N, by omega⟩ (B c)
  have hM_mul : ∀ (B : Fin (N + d) → Polynomial ℝ)
      (hdeg : ∀ c : Fin (N + d), (B c).natDegree < N + d),
      M_eval B = M_eval (fun i => Polynomial.X ^ i.val) *
        Matrix.of (fun (i c : Fin (N + d)) => (B c).coeff i.val) := by
    intro B hdeg
    ext r c
    simp only [M_eval, Matrix.mul_apply, Matrix.of_apply]
    have hB : B c = ∑ i : Fin (N + d), (B c).coeff i.val • (Polynomial.X ^ i.val : Polynomial ℝ) := by
      conv_lhs => rw [(B c).as_sum_range' (N + d) (hdeg c)]
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    by_cases hr : r.val < N
    · simp only [hr, ↓reduceDIte]
      conv_lhs => rw [hB]
      rw [Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    · simp only [hr, ↓reduceDIte]
      conv_lhs => rw [hB]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
  have hM_monic_det : ∀ (B : Fin (N + d) → Polynomial ℝ),
      (∀ c : Fin (N + d), (B c).Monic ∧ (B c).natDegree = c.val) →
      (M_eval B).det = (M_eval (fun i => Polynomial.X ^ i.val)).det := by
    intro B hB
    rw [hM_mul B (fun c => by rw [(hB c).2]; exact c.isLt), Matrix.det_mul]
    have hU : (Matrix.of (fun (i c : Fin (N + d)) => (B c).coeff i.val)).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular]
      · apply Finset.prod_eq_one
        intro c _
        simp only [Matrix.of_apply]
        rw [← (hB c).2]
        exact (hB c).1.leadingCoeff
      · intro i c hic
        simp only [Matrix.of_apply]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hB c).2]; exact hic)
    rw [hU, mul_one]
  let B1 : Fin (N + d) → Polynomial ℝ := fun c => chebP c.val
  have hdet1 : (M_eval B1).det = (M_eval (fun i => Polynomial.X ^ i.val)).det :=
    hM_monic_det B1 (fun c => chebP_monic_and_deg c.val)
  let B2' : Fin (N + d) → Polynomial ℝ := fun c =>
    if c.val < d then Polynomial.X ^ c.val else Polynomial.X ^ (c.val - d) * Q
  have hdet2' : (M_eval B2').det = (M_eval (fun i => Polynomial.X ^ i.val)).det := by
    apply hM_monic_det B2'
    intro c
    simp only [B2']
    split_ifs with hc
    · exact ⟨Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩
    · refine ⟨(Polynomial.monic_X_pow _).mul hQ_monic, ?_⟩
      rw [(Polynomial.monic_X_pow _).natDegree_mul hQ_monic, Polynomial.natDegree_X_pow, hQ_deg]
      omega
  let B2 : Fin (N + d) → Polynomial ℝ := fun c => B2' (blockSwapEquiv N d c)
  have hdet2 : (M_eval B2).det = (-1 : ℝ) ^ (N * d) * (M_eval B1).det := by
    have hsub : M_eval B2 = (M_eval B2').submatrix id (blockSwapEquiv N d) := by
      ext r c; simp [M_eval, B2]
    rw [hsub, Matrix.det_permute', sign_blockSwapEquiv, hdet2', hdet1]
    simp [Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hB1_det : (M_eval B1).det =
      (Matrix.of fun (a b : Fin d) => evalFuncEven k s' a (chebP (N + b.val))).det := by
    let e : Fin N ⊕ Fin d ≃ Fin (N + d) := finSumFinEquiv
    rw [← Matrix.det_submatrix_equiv_self e]
    have hblk : (M_eval B1).submatrix e e =
        Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) 0
          (Matrix.of fun (a : Fin d) (j : Fin N) => evalFuncEven k s' a (chebP j.val))
          (Matrix.of fun (a b : Fin d) => evalFuncEven k s' a (chebP (N + b.val))) := by
      ext (i | a) (j | b)
      · simp only [Matrix.submatrix_apply, M_eval, B1, e, finSumFinEquiv_apply_left,
          Matrix.of_apply, Fin.val_castAdd, i.isLt, ↓reduceDIte, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply, catFunc_chebP_orthonormal]
        by_cases h : i = j
        · subst h; simp
        · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
          simp [h, hne]
      · simp only [Matrix.submatrix_apply, M_eval, B1, e, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd, i.isLt,
          ↓reduceDIte, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, catFunc_chebP_orthonormal]
        have hne : i.val ≠ N + b.val := by omega
        simp [hne]
      · simp only [Matrix.submatrix_apply, M_eval, B1, e, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd,
          show ¬ (N + a.val < N) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
          Matrix.fromBlocks_apply₂₁, Fin.eta]
      · simp only [Matrix.submatrix_apply, M_eval, B1, e, finSumFinEquiv_apply_right,
          Matrix.of_apply, Fin.val_natAdd, show ¬ (N + a.val < N) by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left, Matrix.fromBlocks_apply₂₂, Fin.eta]
    rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hB2_apply : ∀ c : Fin (N + d),
      B2 c = if c.val < N then Polynomial.X ^ c.val * Q else Polynomial.X ^ (c.val - N) := by
    intro c
    have hsw : (blockSwapEquiv N d c).val = if c.val < N then d + c.val else c.val - N := by
      unfold blockSwapEquiv
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      by_cases hc : c.val < N
      · have h1 : finSumFinEquiv.symm c = Sum.inl ⟨c.val, hc⟩ := by
          apply finSumFinEquiv.injective; apply Fin.ext; simp [finSumFinEquiv_apply_left]
        rw [h1]
        simp [Equiv.sumComm_apply, finSumFinEquiv_apply_right, hc]
      · have hc' : c.val - N < d := by omega
        have h1 : finSumFinEquiv.symm c = Sum.inr ⟨c.val - N, hc'⟩ := by
          apply finSumFinEquiv.injective; apply Fin.ext
          simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
        rw [h1]
        simp [Equiv.sumComm_apply, finSumFinEquiv_apply_left, hc]
    simp only [B2, B2', hsw]
    by_cases hc : c.val < N
    · simp only [hc, ↓reduceIte, show ¬ (d + c.val < d) by omega, Nat.add_sub_cancel_left]
    · simp only [hc, ↓reduceIte, show c.val - N < d by omega]
  have hE_Q : ∀ (a : Fin d) (j : ℕ), evalFuncEven k s' a (Polynomial.X ^ j * Q) = 0 := by
    intro a j
    unfold evalFuncEven
    by_cases ha : a.val < s' + 1
    · simp only [ha, ↓reduceDIte, Polynomial.lcoeff_apply, Q]
      have heq : Polynomial.X ^ j * (Polynomial.X ^ s' * chebEven k) =
          Polynomial.X ^ (j + s') * chebEven k := by rw [← mul_assoc, ← pow_add]
      rw [heq, Polynomial.coeff_X_pow_mul']
      by_cases hle : j + s' ≤ a.val
      · simp only [hle, ↓reduceIte]
        have hzero : a.val - (j + s') = 0 := by omega
        rw [hzero]
        exact chebEven_coeff_zero k hk
      · simp [hle]
    · simp only [ha, ↓reduceDIte, AlgHom.toLinearMap_apply, map_mul, Q]
      have hroot : (Polynomial.aeval (chebRootEven k ⟨a.val - (s' + 1), by omega⟩)) (chebEven k) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
            show Polynomial.map (algebraMap ℝ ℝ) (chebEven k) = chebEven k from Polynomial.map_id]
        exact chebEven_eval_chebRootEven k hk ⟨a.val - (s' + 1), by omega⟩
      rw [hroot, mul_zero, mul_zero]
  let H' : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => catFunc (chebP i.val * (Polynomial.X ^ j.val * Q))
  have hB2_det : (M_eval B2).det = H'.det * (confVandermondeEven k s').det := by
    let e : Fin N ⊕ Fin d ≃ Fin (N + d) := finSumFinEquiv
    rw [← Matrix.det_submatrix_equiv_self e]
    have hblk : (M_eval B2).submatrix e e =
        Matrix.fromBlocks H'
          (Matrix.of fun (i : Fin N) (b : Fin d) => catFunc (chebP i.val * Polynomial.X ^ b.val))
          0 (confVandermondeEven k s') := by
      ext (i | a) (j | b)
      · simp only [Matrix.submatrix_apply, M_eval, hB2_apply, e, finSumFinEquiv_apply_left,
          Matrix.of_apply, Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₁₁, H']
      · simp only [Matrix.submatrix_apply, M_eval, hB2_apply, e, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd, i.isLt,
          show ¬ (N + b.val < N) by omega, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left,
          Matrix.fromBlocks_apply₁₂]
      · simp only [Matrix.submatrix_apply, M_eval, hB2_apply, e, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd,
          show ¬ (N + a.val < N) by omega, j.isLt, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Fin.eta]
        exact hE_Q a j.val
      · simp only [Matrix.submatrix_apply, M_eval, hB2_apply, e, finSumFinEquiv_apply_right,
          Matrix.of_apply, Fin.val_natAdd, show ¬ (N + a.val < N) by omega,
          show ¬ (N + b.val < N) by omega, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left,
          Matrix.fromBlocks_apply₂₂, confVandermondeEven, Fin.eta]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁]
  let H : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => catFunc (Polynomial.X ^ i.val * (Polynomial.X ^ j.val * Q))
  have hH'_det : H'.det = H.det := by
    let U : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.of fun i r => (chebP i.val).coeff r.val
    have hHU : H' = U * H := by
      ext i j
      simp only [H', H, U, Matrix.mul_apply, Matrix.of_apply]
      have hP : chebP i.val = ∑ r : Fin N, (chebP i.val).coeff r.val • (Polynomial.X ^ r.val : Polynomial ℝ) := by
        conv_lhs => rw [(chebP i.val).as_sum_range' N (by rw [chebP_natDegree]; exact i.isLt)]
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro r _
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      conv_lhs => rw [hP]
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · apply Finset.prod_eq_one
        intro i _
        simp only [U, Matrix.of_apply]
        have hlc := (chebP_monic i.val).leadingCoeff
        rwa [Polynomial.leadingCoeff, chebP_natDegree] at hlc
      · intro i r hir
        simp only [U, Matrix.of_apply]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [chebP_natDegree]; exact hir)
    rw [hHU, Matrix.det_mul, hU_det, one_mul]
  have hH_eq : H.det = (CiglerConjecture4Even.shiftedHankel (2 * k) ((s' : ℤ) - ((k - 1 : ℕ) : ℤ)) N : ℝ) := by
    unfold CiglerConjecture4Even.shiftedHankel
    change H.det = (Rat.castHom ℝ) _
    rw [RingHom.map_det (Rat.castHom ℝ)]
    congr 1
    ext i j
    simp only [H, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Q]
    have heq : Polynomial.X ^ i.val * (Polynomial.X ^ j.val * (Polynomial.X ^ s' * chebEven k)) =
        Polynomial.X ^ (((i : ℤ) + j + ((s' : ℤ) - ((k - 1 : ℕ) : ℤ)) + ((k - 1 : ℕ) : ℤ)).toNat) * chebEven k := by
      have hpow : i.val + j.val + s' =
          ((i : ℤ) + j + ((s' : ℤ) - ((k - 1 : ℕ) : ℤ)) + ((k - 1 : ℕ) : ℤ)).toNat := by omega
      rw [← hpow, pow_add, pow_add]
      ring
    rw [heq, catFunc_even_catalan_weight k hk ((i : ℤ) + j + ((s' : ℤ) - ((k - 1 : ℕ) : ℤ))) (by omega)]
    rfl
  rw [← hH_eq, ← hH'_det, ← hB2_det, hdet2, hB1_det]
private noncomputable def binomPoly (a : ℕ) : Polynomial ℝ :=
  Polynomial.C (1 / ((2 * a).factorial : ℝ)) *
    ∏ i ∈ Finset.range (2 * a), (Polynomial.X + Polynomial.C ((a : ℝ) - (i : ℝ)))

private lemma binomPoly_eval_nat (a M : ℕ) :
    (binomPoly a).eval (M : ℝ) = ((M + a).choose (2 * a) : ℝ) := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod' : ∏ i ∈ Finset.range (2 * a),
      (Polynomial.X + Polynomial.C ((a : ℝ) - (i : ℝ))).eval (M : ℝ) =
      (((M + a).descFactorial (2 * a) : ℕ) : ℝ) := by
    by_cases hle : 2 * a ≤ M + a
    · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [Nat.cast_sub (by omega : i ≤ M + a), Nat.cast_add]
      ring
    · have hnat_zero : (M + a).descFactorial (2 * a) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hnat_zero, Nat.cast_zero]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : M + a < 2 * a))
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add]
      ring
  rw [hprod', Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hfac : ((2 * a).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfac]

private lemma binomPoly_eval_symm (a : ℕ) (x : ℝ) :
    (binomPoly a).eval (-1 - x) = (binomPoly a).eval x := by
  unfold binomPoly
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_prod]
  congr 1
  have hrefl : ∏ j ∈ Finset.range (2 * a),
      Polynomial.eval x (Polynomial.X + Polynomial.C ((a : ℝ) - ((2 * a - 1 - j : ℕ) : ℝ))) =
      ∏ j ∈ Finset.range (2 * a),
        Polynomial.eval x (Polynomial.X + Polynomial.C ((a : ℝ) - (j : ℝ))) :=
    Finset.prod_range_reflect
      (fun i => Polynomial.eval x (Polynomial.X + Polynomial.C ((a : ℝ) - (i : ℝ)))) (2 * a)
  rw [← hrefl]
  have hneg : ∏ i ∈ Finset.range (2 * a),
      (Polynomial.X + Polynomial.C ((a : ℝ) - (i : ℝ))).eval (-1 - x) =
      ∏ i ∈ Finset.range (2 * a),
        (- (Polynomial.X + Polynomial.C ((a : ℝ) - ((2 * a - 1 - i : ℕ) : ℝ))).eval x) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [Nat.cast_sub (by omega : i ≤ 2 * a - 1), Nat.cast_sub (by omega : 1 ≤ 2 * a)]
    push_cast
    ring
  rw [hneg, Finset.prod_neg, Finset.card_range]
  have heven : (-1 : ℝ) ^ (2 * a) = 1 := by rw [pow_mul]; norm_num
  rw [heven, one_mul]


private noncomputable def extEntryEven (k s' : ℕ) (a : Fin ((s' + 1) + (k - 1))) (M : ℤ) : ℝ :=
  if h : a.val < s' + 1 then
    (-1 : ℝ) ^ (M + (a.val : ℤ)) * (binomPoly a.val).eval (M : ℝ)
  else
    Real.sin ((2 * (M : ℝ) + 1) * chebThetaEven k ⟨a.val - (s' + 1), by omega⟩) /
      Real.sin (chebThetaEven k ⟨a.val - (s' + 1), by omega⟩)

private lemma extEntryEven_nat (k s' : ℕ) (hk : 1 ≤ k) (a : Fin ((s' + 1) + (k - 1))) (M : ℕ) :
    extEntryEven k s' a (M : ℤ) = evalFuncEven k s' a (chebP M) := by
  unfold extEntryEven evalFuncEven
  by_cases ha : a.val < s' + 1
  · simp only [ha, ↓reduceDIte, Polynomial.lcoeff_apply, chebP_coeff]
    rw [Int.cast_natCast, binomPoly_eval_nat, ← Nat.cast_add, zpow_natCast]
  · simp only [ha, ↓reduceDIte, AlgHom.toLinearMap_apply]
    have hev : (Polynomial.aeval (chebRootEven k ⟨a.val - (s' + 1), by omega⟩)) (chebP M) =
        (chebP M).eval (chebRootEven k ⟨a.val - (s' + 1), by omega⟩) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          show Polynomial.map (algebraMap ℝ ℝ) (chebP M) = chebP M from Polynomial.map_id]
    rw [hev]
    have hsin_ne : Real.sin (chebThetaEven k ⟨a.val - (s' + 1), by omega⟩) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (chebThetaEven_pos k hk _)
        (by linarith [chebThetaEven_lt_pi_div_two k hk ⟨a.val - (s' + 1), by omega⟩, Real.pi_pos]))
    rw [div_eq_iff hsin_ne]
    exact (chebP_eval_cos_sq M (chebThetaEven k ⟨a.val - (s' + 1), by omega⟩)).symm

private lemma extEntryEven_symm (k s' : ℕ) (a : Fin ((s' + 1) + (k - 1))) (M : ℤ) :
    extEntryEven k s' a (-1 - M) = - extEntryEven k s' a M := by
  unfold extEntryEven
  by_cases ha : a.val < s' + 1
  · simp only [ha, ↓reduceDIte]
    have hcast : ((-1 - M : ℤ) : ℝ) = -1 - (M : ℝ) := by push_cast; ring
    rw [hcast, binomPoly_eval_symm]
    have hpow : (-1 : ℝ) ^ (-1 - M + (a.val : ℤ)) = - ((-1 : ℝ) ^ (M + (a.val : ℤ))) := by
      have h1 : (-1 : ℝ) ^ (-1 - M + (a.val : ℤ)) * (-1 : ℝ) ^ (M + (a.val : ℤ)) = -1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        have hexp : -1 - M + (a.val : ℤ) + (M + (a.val : ℤ)) = 2 * (a.val : ℤ) - 1 := by ring
        rw [hexp, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
        norm_num
      have h2 : (-1 : ℝ) ^ (M + (a.val : ℤ)) * (-1 : ℝ) ^ (M + (a.val : ℤ)) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        have hexp : M + (a.val : ℤ) + (M + (a.val : ℤ)) = 2 * (M + (a.val : ℤ)) := by ring
        rw [hexp, zpow_mul]
        norm_num
      have h3 := congr_arg (· * (-1 : ℝ) ^ (M + (a.val : ℤ))) h1
      rw [mul_assoc, h2, mul_one] at h3
      linarith
    rw [hpow]; ring
  · simp only [ha, ↓reduceDIte]
    have harg : (2 * ((-1 - M : ℤ) : ℝ) + 1) * chebThetaEven k ⟨a.val - (s' + 1), by omega⟩ =
        - ((2 * (M : ℝ) + 1) * chebThetaEven k ⟨a.val - (s' + 1), by omega⟩) := by
      push_cast; ring
    rw [harg, Real.sin_neg, neg_div]

private noncomputable def christoffelExtEven (k s' : ℕ) (N : ℤ) : ℝ :=
  (-1 : ℝ) ^ (N * (((s' + 1) + (k - 1) : ℕ) : ℤ)) *
    (Matrix.of fun (a b : Fin ((s' + 1) + (k - 1))) => extEntryEven k s' a (N + (b.val : ℤ))).det /
    (confVandermondeEven k s').det

private lemma christoffelExtEven_nat (k s' N : ℕ) (hk : 1 ≤ k) :
    christoffelExtEven k s' (N : ℤ) =
      (CiglerConjecture4Even.shiftedHankel (2 * k) ((s' : ℤ) - ((k - 1 : ℕ) : ℤ)) N : ℝ) := by
  unfold christoffelExtEven
  have hmat : (Matrix.of fun (a b : Fin ((s' + 1) + (k - 1))) =>
        extEntryEven k s' a ((N : ℤ) + (b.val : ℤ))) =
      Matrix.of fun (a b : Fin ((s' + 1) + (k - 1))) =>
        evalFuncEven k s' a (chebP (N + b.val)) := by
    ext a b
    simp only [Matrix.of_apply]
    rw [← Nat.cast_add, extEntryEven_nat k s' hk]
  rw [hmat, ← Nat.cast_mul, zpow_natCast, ← christoffel_det_even k s' N hk]
  exact mul_div_cancel_right₀ _ (confVandermondeEven_det_ne_zero k s' hk)

private lemma christoffelExtEven_zero_of_neg (k s' : ℕ) (N : ℤ)
    (h1 : -((((s' + 1) + (k - 1) : ℕ) : ℤ)) < N) (h2 : N < 0) :
    christoffelExtEven k s' N = 0 := by
  unfold christoffelExtEven
  set d := (s' + 1) + (k - 1)
  let A : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun a b => extEntryEven k s' a (N + (b.val : ℤ))
  have hdet0 : A.det = 0 := by
    let b1 : Fin d := ⟨(-1 - N).toNat, by omega⟩
    let b2 : Fin d := ⟨(-N).toNat, by omega⟩
    have hne : b1 ≠ b2 := by
      intro h
      have hv := congr_arg Fin.val h
      simp only [b1, b2] at hv
      omega
    have hcol : ∀ a : Fin d, A a b1 = - A a b2 := by
      intro a
      simp only [A, Matrix.of_apply, b1, b2]
      have e1 : N + (((-1 - N).toNat : ℕ) : ℤ) = -1 := by omega
      have e2 : N + (((-N).toNat : ℕ) : ℤ) = 0 := by omega
      rw [e1, e2]
      have hsym := extEntryEven_symm k s' a 0
      simpa using hsym
    have hupd : (A.updateCol b1 (fun a => A a b1 + (1 : ℝ) • A a b2)).det = A.det :=
      Matrix.det_updateCol_add_smul_self A hne (1 : ℝ)
    rw [← hupd]
    apply Matrix.det_eq_zero_of_column_eq_zero b1
    intro a
    simp [Matrix.updateCol_self, hcol a]
  change (-1 : ℝ) ^ (N * (d : ℤ)) * A.det / (confVandermondeEven k s').det = 0
  rw [hdet0, mul_zero, zero_div]

private lemma christoffelExtEven_neg_d (k s' : ℕ) (hk : 1 ≤ k) :
    christoffelExtEven k s' (-((((s' + 1) + (k - 1) : ℕ) : ℤ))) =
      (-1 : ℝ) ^ (((s' + 1) + (k - 1)) * (((s' + 1) + (k - 1)) - 1) / 2) := by
  set d := (s' + 1) + (k - 1)
  have h0 : christoffelExtEven k s' 0 = 1 := by
    have := christoffelExtEven_nat k s' 0 hk
    simp only [Nat.cast_zero, CiglerConjecture4Even.shiftedHankel, Matrix.det_fin_zero,
      Rat.cast_one] at this
    exact this
  unfold christoffelExtEven at h0 ⊢
  simp only [zero_mul, zpow_zero, one_mul, zero_add] at h0
  let A0 : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun a b => extEntryEven k s' a (b.val : ℤ)
  have hmat : (Matrix.of fun (a b : Fin d) => extEntryEven k s' a (-(d : ℤ) + (b.val : ℤ))) =
      (-1 : ℝ) • (A0.submatrix id Fin.rev) := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul,
      Matrix.submatrix_apply, id_eq, A0, Fin.val_rev]
    have harg : -(d : ℤ) + (b.val : ℤ) = -1 - ((d - (b.val + 1) : ℕ) : ℤ) := by
      have hb : b.val < d := b.isLt
      omega
    rw [harg, extEntryEven_symm]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, det_submatrix_rev_cols]
  have hsign : (-1 : ℝ) ^ (-(d : ℤ) * (d : ℤ)) * (-1 : ℝ) ^ d = 1 := by
    rw [← zpow_natCast (-1 : ℝ) d, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have heven : 2 ∣ (-(d : ℤ) * (d : ℤ) + (d : ℤ)) := by
      rcases Int.even_or_odd (d : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (1 - 2 * r), by rw [hr]; ring⟩
      · exact ⟨- r * (2 * r + 1), by rw [hr]; ring⟩
    rcases heven with ⟨q, hq⟩
    rw [hq, zpow_mul]
    norm_num
  calc (-1 : ℝ) ^ (-(d : ℤ) * (d : ℤ)) *
        ((-1 : ℝ) ^ d * ((-1 : ℝ) ^ (d * (d - 1) / 2) * A0.det)) / (confVandermondeEven k s').det
      = ((-1 : ℝ) ^ (-(d : ℤ) * (d : ℤ)) * (-1 : ℝ) ^ d) *
        (-1 : ℝ) ^ (d * (d - 1) / 2) * (A0.det / (confVandermondeEven k s').det) := by ring
    _ = 1 * (-1 : ℝ) ^ (d * (d - 1) / 2) * 1 := by rw [hsign, h0]
    _ = (-1 : ℝ) ^ (d * (d - 1) / 2) := by ring

private lemma zpow_neg_one_even_add (x y : ℤ) (h : 2 ∣ (x - y)) :
    (-1 : ℝ) ^ x = (-1 : ℝ) ^ y := by
  rcases h with ⟨q, hq⟩
  have hx : x = y + 2 * q := by omega
  rw [hx, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
  norm_num

private lemma sin_add_nat_mul_pi (x : ℝ) (m : ℕ) :
    Real.sin (x + (m : ℝ) * Real.pi) = (-1 : ℝ) ^ m * Real.sin x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [show x + ((m : ℝ) + 1) * Real.pi = (x + (m : ℝ) * Real.pi) + Real.pi by ring,
        Real.sin_add_pi, ih, pow_succ]
    ring

private lemma sum_fin_succ_eq_choose_two (k : ℕ) :
    ∑ ℓ : Fin (k - 1), (ℓ.val + 1) = k.choose 2 := by
  rw [Nat.choose_two_right]
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 : (k + 1 + 1) - 1 = (k + 1) := by omega
      rw [h1, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h2 : (k + 1) - 1 = k := by omega
      rw [← h2, ih, h2]
      have hdiv : 2 ∣ (k + 1) * k := Nat.even_mul_pred_self (k + 1) |>.two_dvd
      rcases hdiv with ⟨q, hq⟩
      have hmul : (k + 1 + 1) * (k + 1) = 2 * (q + k + 1) := by linarith
      rw [hq, hmul]
      omega

private lemma christoffelExtEven_poly (k s' : ℕ) (hk : 1 ≤ k) (c : ℤ) :
    ∃ P : Polynomial ℝ, ∀ n : ℕ,
      P.eval (n : ℝ) =
        (-1 : ℝ) ^ (n * k.choose 2) * christoffelExtEven k s' ((k : ℤ) * n + c) := by
  set d := (s' + 1) + (k - 1) with hd_def
  let Mpoly : Matrix (Fin d) (Fin d) (Polynomial ℝ) :=
    Matrix.of fun a b =>
      if h : a.val < s' + 1 then
        Polynomial.C ((-1 : ℝ) ^ (b.val + a.val)) *
          (binomPoly a.val).comp
            (Polynomial.C (k : ℝ) * Polynomial.X +
              Polynomial.C ((c + (b.val : ℤ) : ℤ) : ℝ))
      else
        Polynomial.C (Real.sin ((2 * ((c + (b.val : ℤ) : ℤ) : ℝ) + 1) *
            chebThetaEven k ⟨a.val - (s' + 1), by omega⟩) /
          Real.sin (chebThetaEven k ⟨a.val - (s' + 1), by omega⟩))
  refine ⟨Polynomial.C ((-1 : ℝ) ^ (c * ((k - 1 : ℕ) : ℤ)) / (confVandermondeEven k s').det) *
      Mpoly.det, ?_⟩
  intro n
  set N : ℤ := (k : ℤ) * n + c with hN_def
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hev_det : Mpoly.det.eval (n : ℝ) =
      (Mpoly.map (Polynomial.evalRingHom (n : ℝ))).det := by
    change (Polynomial.evalRingHom (n : ℝ)) Mpoly.det = _
    rw [RingHom.map_det]
    rfl
  rw [hev_det]
  let A : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun a b => extEntryEven k s' a (N + (b.val : ℤ))
  let D : Fin d → ℝ := fun a =>
    if a.val < s' + 1 then (-1 : ℝ) ^ N
    else (-1 : ℝ) ^ (n * (a.val - (s' + 1) + 1))
  have hA_eq : A = Matrix.diagonal D * Mpoly.map (Polynomial.evalRingHom (n : ℝ)) := by
    ext a b
    simp only [A, Matrix.diagonal_mul, Matrix.map_apply, Mpoly, Matrix.of_apply, D, extEntryEven,
      Polynomial.coe_evalRingHom]
    by_cases ha : a.val < s' + 1
    · simp only [ha, ↓reduceDIte, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      have harg : (k : ℝ) * (n : ℝ) + ((c + (b.val : ℤ) : ℤ) : ℝ) =
          ((N + (b.val : ℤ) : ℤ) : ℝ) := by
        rw [hN_def]; push_cast; ring
      rw [harg]
      have hpow : (-1 : ℝ) ^ (N + (b.val : ℤ) + (a.val : ℤ)) =
          (-1 : ℝ) ^ N * (-1 : ℝ) ^ (b.val + a.val) := by
        rw [add_assoc, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← Nat.cast_add, zpow_natCast]
      rw [hpow]; ring
    · simp only [ha, ↓reduceDIte, ↓reduceIte, Polynomial.eval_C]
      rw [← mul_div_assoc]
      congr 1
      have hperiod : (2 * ((N + (b.val : ℤ) : ℤ) : ℝ) + 1) *
            chebThetaEven k ⟨a.val - (s' + 1), by omega⟩ =
          (2 * ((c + (b.val : ℤ) : ℤ) : ℝ) + 1) *
            chebThetaEven k ⟨a.val - (s' + 1), by omega⟩ +
          ((n * (a.val - (s' + 1) + 1) : ℕ) : ℝ) * Real.pi := by
        unfold chebThetaEven
        have hden : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hN_def]
        push_cast
        field_simp [hden]
        ring
      rw [hperiod, sin_add_nat_mul_pi]
  have hD_prod : ∏ a : Fin d, D a = (-1 : ℝ) ^ (N * ((s' + 1 : ℕ) : ℤ)) *
      (-1 : ℝ) ^ (n * k.choose 2) := by
    let e : Fin (s' + 1) ⊕ Fin (k - 1) ≃ Fin d := finSumFinEquiv
    rw [← Equiv.prod_comp e D, Fintype.prod_sum_type]
    congr 1
    · have h1 : ∀ x : Fin (s' + 1), D (e (Sum.inl x)) = (-1 : ℝ) ^ N := by
        intro x
        dsimp only [D, e]
        have hval : (finSumFinEquiv (Sum.inl x : Fin (s' + 1) ⊕ Fin (k - 1))).val = x.val := by
          rw [finSumFinEquiv_apply_left]; rfl
        simp only [hval, x.isLt, ↓reduceIte]
      simp_rw [h1]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← zpow_mul]
    · have h2 : ∀ ℓ : Fin (k - 1), D (e (Sum.inr ℓ)) = (-1 : ℝ) ^ (n * (ℓ.val + 1)) := by
        intro ℓ
        dsimp only [D, e]
        have hval : (finSumFinEquiv (Sum.inr ℓ : Fin (s' + 1) ⊕ Fin (k - 1))).val = (s' + 1) + ℓ.val := by
          rw [finSumFinEquiv_apply_right]; rfl
        simp only [hval, show ¬ ((s' + 1) + ℓ.val < s' + 1) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      simp_rw [h2]
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, sum_fin_succ_eq_choose_two]
  have hdetA : A.det = (-1 : ℝ) ^ (N * ((s' + 1 : ℕ) : ℤ)) * (-1 : ℝ) ^ (n * k.choose 2) *
      (Mpoly.map (Polynomial.evalRingHom (n : ℝ))).det := by
    rw [hA_eq, Matrix.det_mul, Matrix.det_diagonal, hD_prod]
  unfold christoffelExtEven
  change ((-1 : ℝ) ^ (c * ((k - 1 : ℕ) : ℤ)) / (confVandermondeEven k s').det) *
      (Mpoly.map (Polynomial.evalRingHom (n : ℝ))).det =
    (-1 : ℝ) ^ (n * k.choose 2) * ((-1 : ℝ) ^ (N * (d : ℤ)) * A.det / (confVandermondeEven k s').det)
  rw [hdetA]
  have hsq : (-1 : ℝ) ^ (n * k.choose 2) * (-1 : ℝ) ^ (n * k.choose 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign : (-1 : ℝ) ^ (N * (d : ℤ)) * (-1 : ℝ) ^ (N * ((s' + 1 : ℕ) : ℤ)) =
      (-1 : ℝ) ^ (c * ((k - 1 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    apply zpow_neg_one_even_add
    have hk_even : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    rcases hk_even with ⟨r, hr⟩
    refine ⟨(n : ℤ) * (r : ℤ) + N * ((s' + 1 : ℕ) : ℤ), ?_⟩
    have hr_int : (k : ℤ) * ((k - 1 : ℕ) : ℤ) = 2 * (r : ℤ) := by exact_mod_cast hr
    rw [hN_def, hd_def]
    push_cast
    linear_combination (n : ℤ) * hr_int
  calc ((-1 : ℝ) ^ (c * ((k - 1 : ℕ) : ℤ)) / (confVandermondeEven k s').det) *
        (Mpoly.map (Polynomial.evalRingHom (n : ℝ))).det
      = 1 * (-1 : ℝ) ^ (c * ((k - 1 : ℕ) : ℤ)) *
          (Mpoly.map (Polynomial.evalRingHom (n : ℝ))).det / (confVandermondeEven k s').det := by ring
    _ = ((-1 : ℝ) ^ (n * k.choose 2) * (-1 : ℝ) ^ (n * k.choose 2)) *
          ((-1 : ℝ) ^ (N * (d : ℤ)) * (-1 : ℝ) ^ (N * ((s' + 1 : ℕ) : ℤ))) *
          (Mpoly.map (Polynomial.evalRingHom (n : ℝ))).det / (confVandermondeEven k s').det := by
          rw [hsq, hsign]
    _ = (-1 : ℝ) ^ (n * k.choose 2) * ((-1 : ℝ) ^ (N * (d : ℤ)) *
          ((-1 : ℝ) ^ (N * ((s' + 1 : ℕ) : ℤ)) * (-1 : ℝ) ^ (n * k.choose 2) *
            (Mpoly.map (Polynomial.evalRingHom (n : ℝ))).det) /
          (confVandermondeEven k s').det) := by ring
private lemma rat_poly_of_real_poly (f : ℕ → ℚ)
    (h : ∃ P : Polynomial ℝ, ∀ n : ℕ, P.eval (n : ℝ) = (f n : ℝ)) :
    ∃ Q : Polynomial ℚ, ∀ n : ℕ, Q.eval (n : ℚ) = f n := by
  rcases h with ⟨P, hP⟩
  set D := P.natDegree
  let S : Finset ℕ := Finset.range (D + 1)
  let Q : Polynomial ℚ := Lagrange.interpolate S (fun i => (i : ℚ)) f
  have hinj : Set.InjOn (fun i : ℕ => (i : ℚ)) (S : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  have hQ_eval : ∀ i ∈ S, Q.eval (i : ℚ) = f i := fun i hi =>
    Lagrange.eval_interpolate_at_node f hinj hi
  have hQ_deg : Q.natDegree ≤ D := by
    have hlt := Lagrange.degree_interpolate_lt f hinj
    rw [Finset.card_range] at hlt
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · rw [Polynomial.degree_eq_natDegree hQ0] at hlt
      exact_mod_cast Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  let R : Polynomial ℝ := Q.map (Rat.castHom ℝ) - P
  have hR_deg : R.natDegree ≤ D := by
    calc R.natDegree
        ≤ max (Q.map (Rat.castHom ℝ)).natDegree P.natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ max Q.natDegree D := max_le_max (Polynomial.natDegree_map_le) (le_refl D)
      _ ≤ D := max_le hQ_deg (le_refl D)
  have hR_roots : ∀ x ∈ S.image (fun i : ℕ => (i : ℝ)), R.eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    simp only [R, Polynomial.eval_sub]
    have h1 : ((Q.eval (i : ℚ) : ℚ) : ℝ) = (f i : ℝ) := by rw [hQ_eval i hi]
    have h2 : Polynomial.eval (i : ℝ) (Q.map (Rat.castHom ℝ)) = ((Q.eval (i : ℚ) : ℚ) : ℝ) := by
      simp
    rw [h2, h1, hP i, sub_self]
  have hcard : (S.image (fun i : ℕ => (i : ℝ))).card = D + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hR0 : R = 0 := by
    by_contra hne
    have hle := Polynomial.card_le_degree_of_subset_roots (p := R)
      (Z := S.image (fun i : ℕ => (i : ℝ))) (by
        intro x hx
        rw [Polynomial.mem_roots hne, Polynomial.IsRoot]
        exact hR_roots x hx)
    rw [hcard] at hle
    omega
  have hQP : Q.map (Rat.castHom ℝ) = P := sub_eq_zero.mp hR0
  refine ⟨Q, fun n => ?_⟩
  apply Rat.cast_injective (α := ℝ)
  have h1 : ((Q.eval (n : ℚ) : ℚ) : ℝ) = (Q.map (Rat.castHom ℝ)).eval (n : ℝ) := by
    simp
  rw [h1, hQP, hP n]


theorem wishpool_solution : wishpool_target_prop := by
  intro k j m hk hj
  apply rat_poly_of_real_poly
  by_cases hm : -((k - 1 : ℕ) : ℤ) ≤ m
  · set s' := (m + ((k - 1 : ℕ) : ℤ)).toNat
    have hsm : (s' : ℤ) - ((k - 1 : ℕ) : ℤ) = m := by omega
    rcases christoffelExtEven_poly k s' hk (j : ℤ) with ⟨P, hP⟩
    refine ⟨P, fun n => ?_⟩
    rw [hP n]
    have hN : (k : ℤ) * (n : ℤ) + (j : ℤ) = ((k * n + j : ℕ) : ℤ) := by
      push_cast; ring
    rw [hN, christoffelExtEven_nat k s' (k * n + j) hk, hsm]
    push_cast
    rfl
  · push Not at hm
    set m0 := (1 - (k : ℤ) - m).toNat
    have hm0_pos : 1 ≤ m0 := by omega
    have hm_eq : m = 1 - (k : ℤ) - (m0 : ℤ) := by omega
    set d := (m0 + 1) + (k - 1)
    have hd_eq : d = m0 + k := by omega
    rcases christoffelExtEven_poly k m0 hk ((j : ℤ) - (d : ℤ)) with ⟨P, hP⟩
    refine ⟨Polynomial.C ((-1 : ℝ) ^ (d * (d - 1) / 2)) * P, fun n => ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, hP n]
    set N := k * n + j
    have harg : (k : ℤ) * (n : ℤ) + ((j : ℤ) - (d : ℤ)) = (N : ℤ) - (d : ℤ) := by
      push_cast [N]; ring
    rw [harg]
    have hmain : (-1 : ℝ) ^ (d * (d - 1) / 2) * christoffelExtEven k m0 ((N : ℤ) - (d : ℤ)) =
        (CiglerConjecture4Even.shiftedHankel (2 * k) m N : ℝ) := by
      by_cases hN0 : N = 0
      · rw [hN0]
        simp only [Nat.cast_zero, zero_sub, CiglerConjecture4Even.shiftedHankel,
          Matrix.det_fin_zero, Rat.cast_one]
        rw [christoffelExtEven_neg_d k m0 hk, ← pow_add, ← two_mul, pow_mul]
        norm_num
      · by_cases hNd : N < d
        · have hneg1 : -((d : ℕ) : ℤ) < (N : ℤ) - (d : ℤ) := by omega
          have hneg2 : (N : ℤ) - (d : ℤ) < 0 := by omega
          rw [christoffelExtEven_zero_of_neg k m0 _ hneg1 hneg2, mul_zero, hm_eq,
              cigler_reflection_even_zero k m0 N (by omega) (by omega), Rat.cast_zero]
        · push Not at hNd
          set N' := N - d
          have hN_eq : N = N' + (m0 + k) := by omega
          have hsub : (N : ℤ) - (d : ℤ) = (N' : ℤ) := by omega
          rw [hsub, christoffelExtEven_nat k m0 N' hk, hN_eq, hm_eq,
              cigler_reflection_even k m0 N' hk hm0_pos, hd_eq]
          push_cast
          rfl
    calc (-1 : ℝ) ^ (d * (d - 1) / 2) *
          ((-1 : ℝ) ^ (n * k.choose 2) * christoffelExtEven k m0 ((N : ℤ) - (d : ℤ)))
        = (-1 : ℝ) ^ (n * k.choose 2) *
          ((-1 : ℝ) ^ (d * (d - 1) / 2) * christoffelExtEven k m0 ((N : ℤ) - (d : ℤ))) := by ring
      _ = (-1 : ℝ) ^ (n * k.choose 2) * (CiglerConjecture4Even.shiftedHankel (2 * k) m N : ℝ) := by
          rw [hmain]
      _ = (((-1 : ℚ) ^ (n * k.choose 2) * CiglerConjecture4Even.shiftedHankel (2 * k) m N : ℚ) : ℝ) := by
          push_cast; rfl
