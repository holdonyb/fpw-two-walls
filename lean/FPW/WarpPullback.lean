import FPW.WallModes
import FPW.WallModesODE
import FPW.WarpCylinder
import FPW.Radiation

/-!
The physical field is only required to be continuous on the closed cylinder.
Every use of its Cartesian Hessian is confined to the open Helmholtz domain.
-/

noncomputable section

namespace FPW.WarpPullback

open Set ModeBanach WarpCylinder WallModes
open scoped Topology

variable {T L : ℝ} {s : ℕ} {F : ℂ → ℂ} {D : Set ℂ} {g : ℤ → ℂ}

def Hess (F : ℂ → ℂ) (w : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ F) w

/-- The Hessian need not be symmetric for the two mixed terms to cancel. -/
theorem rotated_trace (H : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (z : ℂ) :
    H z z + H (Complex.I * z) (Complex.I * z) =
      (‖z‖ ^ 2 : ℝ) • (H 1 1 + H Complex.I Complex.I) := by
  have h (p q : ℝ) :
      H (p • (1 : ℂ) + q • Complex.I) (p • (1 : ℂ) + q • Complex.I) +
      H ((-q) • (1 : ℂ) + p • Complex.I) ((-q) • (1 : ℂ) + p • Complex.I) =
      (p*p+q*q) • (H 1 1 + H Complex.I Complex.I) := by
    simp only [map_add, map_smul, add_apply, smul_apply]
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have hi : (-z.im) • (1 : ℂ) + z.re • Complex.I = Complex.I * z := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have he := h z.re z.im
  rw [hz, hi, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq] at he
  exact he

private theorem field_D (hF : Helmholtz 1 F D) (hD : IsOpen D) :
    ContDiffOn ℝ 1 (fderiv ℝ F) D :=
  hF.1.fderiv_of_isOpen hD (by norm_num)

private theorem hasD (hF : Helmholtz 1 F D) (hD : IsOpen D) {w : ℂ} (hw : w ∈ D) :
    HasFDerivAt F (fderiv ℝ F w) w :=
  ((hF.1.contDiffAt (hD.mem_nhds hw)).differentiableAt (by norm_num)).hasFDerivAt

private theorem hasDD (hF : Helmholtz 1 F D) (hD : IsOpen D) {w : ℂ} (hw : w ∈ D) :
    HasFDerivAt (fderiv ℝ F) (Hess F w) w :=
  (((field_D hF hD).contDiffAt (hD.mem_nhds hw)).differentiableAt one_ne_zero).hasFDerivAt

theorem second_eq (hF : Helmholtz 1 F D) (hD : IsOpen D) {w : ℂ} (hw : w ∈ D) (v : ℂ) :
    second F v w = Hess F w v v := by
  have h := (hasDD hF hD hw).clm_apply (hasFDerivAt_const v w)
  unfold second
  rw [h.fderiv]
  simp

theorem pde_at (hF : Helmholtz 1 F D) (hD : IsOpen D) {w : ℂ} (hw : w ∈ D) (z r : ℂ) :
    (Hess F w z z + fderiv ℝ F w r) +
      (Hess F w (Complex.I*z) (Complex.I*z) + fderiv ℝ F w (-r)) +
      (‖z‖^2 : ℝ) • F w = 0 := by
  have h := hF.2 w hw
  rw [Complex.ofReal_one, one_pow, one_mul, second_eq hF hD hw, second_eq hF hD hw] at h
  rw [map_neg, add_add_add_comm, add_neg_cancel, add_zero, rotated_trace, ← smul_add, h,
    smul_zero]

/-- Actual pullback and four physical derivatives used in the signed modal ODE. -/
def pos (a : ℝ) (g : ℤ → ℂ) (x t : ℝ) : ℂ := P a g (coord x t)
def vel (a : ℝ) (g : ℤ → ℂ) (x t : ℝ) : ℂ := P₁ a g (coord x t)
def acc (a : ℝ) (g : ℤ → ℂ) (x t : ℝ) : ℂ := P₂ a g (coord x t)

def U (a : ℝ) (g : ℤ → ℂ) (F : ℂ → ℂ) (x t : ℝ) : ℂ := F (pos a g x t)

def Ux (a : ℝ) (g : ℤ → ℂ) (F : ℂ → ℂ) (x t : ℝ) : ℂ :=
  fderiv ℝ F (pos a g x t) (vel a g x t)

def Ut (a : ℝ) (g : ℤ → ℂ) (F : ℂ → ℂ) (x t : ℝ) : ℂ :=
  fderiv ℝ F (pos a g x t) (Complex.I * vel a g x t)

def Uxx (a : ℝ) (g : ℤ → ℂ) (F : ℂ → ℂ) (x t : ℝ) : ℂ :=
  Hess F (pos a g x t) (vel a g x t) (vel a g x t) +
    fderiv ℝ F (pos a g x t) (acc a g x t)

def Utt (a : ℝ) (g : ℤ → ℂ) (F : ℂ → ℂ) (x t : ℝ) : ℂ :=
  Hess F (pos a g x t) (Complex.I * vel a g x t) (Complex.I * vel a g x t) +
    fderiv ℝ F (pos a g x t) (-acc a g x t)

theorem U_periodic (a : ℝ) (g : ℤ → ℂ) (F : ℂ → ℂ) (x : ℝ) :
    Function.Periodic (U a g F x) (2 * Real.pi) := by
  intro t
  unfold U pos
  apply congrArg F
  apply P_eq_of_exp_eq
  rw [coord, coord, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    add_mul, ← add_assoc]
  exact Complex.exp_periodic _

private theorem pos_x (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    {x : ℝ} (hx : x ∈ Ioo 0 T) (t : ℝ) :
    HasDerivAt (fun y => pos a g y t) (vel a g x t) x :=
  (P_x a hg hs (Ioo_subset_Icc_self hx) t).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private theorem pos_xx (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    {x : ℝ} (hx : x ∈ Ioo 0 T) (t : ℝ) :
    HasDerivAt (fun y => vel a g y t) (acc a g x t) x :=
  (P_xx a hg hs (Ioo_subset_Icc_self hx) t).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

theorem U_x (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hF : Helmholtz 1 F D) (hD : IsOpen D)
    {x : ℝ} (hx : x ∈ Ioo 0 T) {t : ℝ} (hw : pos a g x t ∈ D) :
    HasDerivAt (fun y => U a g F y t) (Ux a g F x t) x :=
  (hasD hF hD hw).comp_hasDerivAt x (pos_x a hg hs hx t)

private theorem chain_second {p v : ℝ → ℂ} {r : ℂ} {x : ℝ}
    (hF : Helmholtz 1 F D) (hD : IsOpen D) (hp : p x ∈ D)
    (hd : HasDerivAt p (v x) x) (hv : HasDerivAt v r x) :
    HasDerivAt (fun y => fderiv ℝ F (p y) (v y))
      (Hess F (p x) (v x) (v x) + fderiv ℝ F (p x) r) x :=
  ((hasDD hF hD hp).comp_hasDerivAt x hd).clm_apply hv

theorem U_xx (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hF : Helmholtz 1 F D) (hD : IsOpen D)
    {x : ℝ} (hx : x ∈ Ioo 0 T) {t : ℝ} (hw : pos a g x t ∈ D) :
    HasDerivAt (fun y => Ux a g F y t) (Uxx a g F x t) x :=
  chain_second (p := fun y => pos a g y t) (v := fun y => vel a g y t)
    hF hD hw (pos_x a hg hs hx t) (pos_xx a hg hs hx t)

theorem U_t (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hF : Helmholtz 1 F D) (hD : IsOpen D)
    {x : ℝ} (hx : x ∈ Ioo 0 T) {t : ℝ} (hw : pos a g x t ∈ D) :
    HasDerivAt (U a g F x) (Ut a g F x t) t :=
  (hasD hF hD hw).comp_hasDerivAt t (P_t a hg hs (Ioo_subset_Icc_self hx) t)

theorem U_tt (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hF : Helmholtz 1 F D) (hD : IsOpen D)
    {x : ℝ} (hx : x ∈ Ioo 0 T) {t : ℝ} (hw : pos a g x t ∈ D) :
    HasDerivAt (Ut a g F x) (Utt a g F x t) t :=
  chain_second (p := pos a g x) (v := fun y => Complex.I * vel a g x y)
    hF hD hw (P_t a hg hs (Ioo_subset_Icc_self hx) t) (P_tt a hg hs (Ioo_subset_Icc_self hx) t)

private theorem coord_cont : Continuous (fun p : ℝ × ℝ => coord p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

theorem pos_cont (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s) :
    ContinuousOn (Function.uncurry (pos a g)) (closedRegion T) := by
  have h : ContinuousOn (P a g) (strip T) :=
    (continuousOn_const.mul Complex.continuous_exp.continuousOn).mul
      (continuousOn_const.add (jet_continuousOn hg hs (by decide : 0 ≤ 2)))
  exact h.comp coord_cont.continuousOn (fun _ hp => coord_mem hp.1 _)

theorem vel_cont (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s) :
    ContinuousOn (Function.uncurry (vel a g)) (closedRegion T) := by
  have h : ContinuousOn (P₁ a g) (strip T) :=
    (continuousOn_const.mul Complex.continuous_exp.continuousOn).mul
      ((continuousOn_const.add (jet_continuousOn hg hs (by decide : 0 ≤ 2))).add
        (jet_continuousOn hg hs (by decide : 1 ≤ 2)))
  exact h.comp coord_cont.continuousOn (fun _ hp => coord_mem hp.1 _)

theorem acc_cont (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s) :
    ContinuousOn (Function.uncurry (acc a g)) (closedRegion T) := by
  have h : ContinuousOn (P₂ a g) (strip T) :=
    (continuousOn_const.mul Complex.continuous_exp.continuousOn).mul
      (((continuousOn_const.add (jet_continuousOn hg hs (by decide : 0 ≤ 2))).add
        (continuousOn_const.mul (jet_continuousOn hg hs (by decide : 1 ≤ 2)))).add
          (jet_continuousOn hg hs (by decide : 2 ≤ 2)))
  exact h.comp coord_cont.continuousOn (fun _ hp => coord_mem hp.1 _)

private theorem region_subset (T : ℝ) : region T ⊆ closedRegion T :=
  fun _ hp => ⟨Ioo_subset_Icc_self hp.1, hp.2⟩

theorem U_cont (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    {K : Set ℂ} (hFc : ContinuousOn F K)
    (hK : ∀ x ∈ Icc 0 T, ∀ t, pos a g x t ∈ K) :
    ContinuousOn (Function.uncurry (U a g F)) (closedRegion T) :=
  hFc.comp (pos_cont a hg hs) (fun _ hp => hK _ hp.1 _)

/-- No assumption on the physical field's derivatives at either end circle. -/
theorem cylinder (a : ℝ) (hL : 0 ≤ L) (hs : 4 ≤ s) (u : ModeBanach.Space)
    {K : Set ℂ} (hFc : ContinuousOn F K)
    (hK : ∀ x ∈ Icc 0 (2*L), ∀ t, pos a (coeff L s u) x t ∈ K)
    (hF : Helmholtz 1 F D) (hD : IsOpen D)
    (hpos : ∀ x ∈ Ioo 0 (2*L), ∀ t, pos a (coeff L s u) x t ∈ D) :
    WallModes.Cylinder L a s u (U a (coeff L s u) F)
      (Ux a (coeff L s u) F) (Uxx a (coeff L s u) F)
      (Ut a (coeff L s u) F) (Utt a (coeff L s u) F) := by
  let g := coeff L s u
  have hg := coeff_shapeData hL s u
  have hp := (pos_cont a hg hs).mono (region_subset _)
  have hv := (vel_cont a hg hs).mono (region_subset _)
  have ha := (acc_cont a hg hs).mono (region_subset _)
  have hmap : MapsTo (Function.uncurry (pos a g)) (region (2*L)) D :=
    fun _ h => hpos _ h.1 _
  have hgrad := (field_D hF hD).continuousOn.comp hp hmap
  have hhes : ContinuousOn (Hess F) D :=
    ((field_D hF hD).fderiv_of_isOpen hD (by norm_num : 0 + 1 ≤ (1 : WithTop ℕ∞))).continuousOn
  have hsec := hhes.comp hp hmap
  have ht : ContinuousOn (fun p => Complex.I * vel a g p.1 p.2) (region (2*L)) :=
    continuousOn_const.mul hv
  exact {
    cont := U_cont a hg hs hFc hK
    cont_x := hgrad.clm_apply hv
    cont_xx := ((hsec.clm_apply hv).clm_apply hv).add (hgrad.clm_apply ha)
    cont_t := hgrad.clm_apply ht
    cont_tt := ((hsec.clm_apply ht).clm_apply ht).add (hgrad.clm_apply ha.neg)
    deriv_x := fun x hx t => U_x a hg hs hF hD hx (hpos x hx t)
    deriv_xx := fun x hx t => U_xx a hg hs hF hD hx (hpos x hx t)
    deriv_t := fun x hx t => U_t a hg hs hF hD hx (hpos x hx t)
    deriv_tt := fun x hx t => U_tt a hg hs hF hD hx (hpos x hx t)
    period := fun x _ => U_periodic a g F x
    equation := fun x hx t => pde_at hF hD (hpos x hx t) _ _ }

theorem pos_mem_compl {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : WarpCylinder.Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    {x : ℝ} (hx : x ∈ Icc 0 (2*L)) (t : ℝ) :
    pos a (coeff L s u) x t ∈ (shapeDomain e a)ᶜ := by
  rcases hx.1.eq_or_lt with h | h
  · subst x
    rw [pos, P_inner a hL.le u hs, ← hi]
    have hw : shapeWall e a t ∈ frontier (shapeDomain e a) := by
      rw [← shapeWall_range e ha]
      exact mem_range_self _
    have hopen : IsOpen (shapeDomain e a) := e.isOpenMap _ Metric.isOpen_ball
    rw [frontier, hopen.interior_eq] at hw
    exact hw.2
  · exact fun hmem => P_mem_exterior ha hab hL hb hs hsmall hi ho (x := x)
      ⟨h, hx.2⟩ t (subset_closure hmem)

/-- The actual cylinder of the physical exterior solution. -/
theorem cylinder_exterior {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : WarpCylinder.Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    (hFc : ContinuousOn F (shapeDomain e a)ᶜ)
    (hF : Helmholtz 1 F (exterior (shapeDomain e a))) :
    WallModes.Cylinder L a s u (U a (coeff L s u) F)
      (Ux a (coeff L s u) F) (Uxx a (coeff L s u) F)
      (Ut a (coeff L s u) F) (Utt a (coeff L s u) F) := by
  exact cylinder a hL.le hs u hFc
    (fun _ hx t => pos_mem_compl ha hab hL hb hs hsmall hi ho hx t) hF
    (exterior_open _) (fun x hx t => P_mem_exterior ha hab hL hb hs hsmall hi ho
      (x := x) ⟨hx.1, hx.2.le⟩ t)

theorem U_inner_zero {a : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hs : 4 ≤ s)
    {u : ModeBanach.Space} {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (hzero : ∀ z ∈ frontier (shapeDomain e a), F z = 0) (t : ℝ) :
    U a (coeff L s u) F 0 t = 0 := by
  rw [U, pos, P_inner a hL u hs, ← hi]
  apply hzero
  rw [← shapeWall_range e ha]
  exact mem_range_self _


/-! Outer observations use only the physical derivative on a collar.
The inner Dirichlet trace remains a value condition. -/

theorem U_x_within (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hF : Helmholtz 1 F D) (hD : IsOpen D)
    {x : ℝ} (hx : x ∈ Icc 0 T) {t : ℝ} (hw : pos a g x t ∈ D) :
    HasDerivWithinAt (fun y => U a g F y t) (Ux a g F x t) (Icc 0 T) x :=
  (hasD hF hD hw).comp_hasDerivWithinAt x (P_x a hg hs hx t)

theorem Ux_collar (a : ℝ) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hF : Helmholtz 1 F D) (hD : IsOpen D) {c : ℝ} (hc : 0 ≤ c)
    (hpos : ∀ x ∈ Icc c T, ∀ t, pos a g x t ∈ D) :
    ContinuousOn (Function.uncurry (Ux a g F)) (Icc c T ×ˢ univ) := by
  have hsub : Icc c T ×ˢ (univ : Set ℝ) ⊆ closedRegion T :=
    fun _ hp => ⟨⟨hc.trans hp.1.1, hp.1.2⟩, hp.2⟩
  exact ((field_D hF hD).continuousOn.comp ((pos_cont a hg hs).mono hsub)
    (fun _ hp => hpos _ hp.1 _)).clm_apply ((vel_cont a hg hs).mono hsub)

theorem Ux_collar_exterior {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : WarpCylinder.Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    (hF : Helmholtz 1 F (exterior (shapeDomain e a))) :
    ContinuousOn (Function.uncurry (Ux a (coeff L s u) F)) (Icc L (2*L) ×ˢ univ) :=
  Ux_collar a (coeff_shapeData hL.le s u) hs hF (exterior_open _) hL.le
    (fun _ hx t => P_mem_exterior ha hab hL hb hs hsmall hi ho
      ⟨hL.trans_le hx.1, hx.2⟩ t)

/-- Direct interface to the real-cylinder mode equations for the actual
physical exterior field. -/
theorem physical_exterior {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : WarpCylinder.Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    (hFc : ContinuousOn F (shapeDomain e a)ᶜ)
    (hF : Helmholtz 1 F (exterior (shapeDomain e a)))
    (hzero : ∀ z ∈ frontier (shapeDomain e a), F z = 0) :
    WallSolution.Physical L a s u (WallModes.mode (U a (coeff L s u) F))
      (WallModes.mode (Ux a (coeff L s u) F)) :=
  (cylinder_exterior ha hab hL hb hs hsmall hi ho hFc hF).physical
    hL hs (U_inner_zero ha hL.le hs hi hzero)

/-- Only the actual value of the packed outer endpoint must be supplied. -/
theorem terminal_exterior {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : WarpCylinder.Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    (hFc : ContinuousOn F (shapeDomain e a)ᶜ)
    (hF : Helmholtz 1 F (exterior (shapeDomain e a)))
    (hzero : ∀ z ∈ frontier (shapeDomain e a), F z = 0)
    {z : StripEndpoint}
    (hz : StripPacked.endpoint s z =
      (fun n => WallModes.mode (U a (coeff L s u) F) n (2*L))) (K : ℕ) :
    WallSolution.Terminal L a s K u z (WallModes.mode (U a (coeff L s u) F))
      (WallModes.mode (Ux a (coeff L s u) F)) :=
  (cylinder_exterior ha hab hL hb hs hsmall hi ho hFc hF).terminal
    hL hs (U_inner_zero ha hL.le hs hi hzero) (by linarith : L < 2*L)
    (Ux_collar_exterior ha hab hL hb hs hsmall hi ho hF) hz K


/-! Effective incident fields need only be regular on the physical chart,
for example on a fixed ball about zero. -/

open Metric

theorem pos_mem_ball {a R : ℝ} (ha : 0 < a) (hg : shapeData T s g) (hs : 4 ≤ s)
    (hR : a * Real.exp T * (1 + budget T s g) < R) {x : ℝ} (hx : x ∈ Icc 0 T) (t : ℝ) :
    pos a g x t ∈ ball (0 : ℂ) R :=
  mem_ball_zero_iff.mpr ((P_norm_bound ha hg hs (coord_mem hx t)).trans_lt hR)

theorem eventually_chart_in_ball {a R : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (s : ℕ)
    (hR : a * Real.exp (2*L) < R) :
    ∀ᶠ u : ModeBanach.Space in 𝓝 0,
      a * Real.exp (2*L) * (1 + budget (2*L) s (coeff L s u)) < R := by
  have hc : Continuous (fun u : ModeBanach.Space =>
      a * Real.exp (2*L) * (1 + 3 * ‖u‖ * ∑' n, decay n)) := by fun_prop
  have ht := hc.continuousAt (x := 0) |>.eventually
    (gt_mem_nhds (show a * Real.exp (2*L) *
      (1 + 3 * ‖(0 : ModeBanach.Space)‖ * ∑' n, decay n) < R by simpa using hR))
  filter_upwards [ht] with u hu
  have hd : 0 ≤ ∑' n, decay n := tsum_nonneg (fun _ => by unfold decay; positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (coeff_shapeSize hL s u) hd))
    (by positivity : 0 ≤ a * Real.exp (2*L))) hu

theorem local_cylinder {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : WarpCylinder.Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    {v w G : Field} (hD : IsOpen D)
    (hwhere : ∀ x ∈ Icc 0 (2*L), ∀ t, pos a (coeff L s u) x t ∈ D)
    (hv : Helmholtz 1 v D) (hw : Radiator 1 (shapeDomain e a) w G) :
    WallModes.Cylinder L a s u (U a (coeff L s u) (v+w))
      (Ux a (coeff L s u) (v+w)) (Uxx a (coeff L s u) (v+w))
      (Ut a (coeff L s u) (v+w)) (Utt a (coeff L s u) (v+w)) ∧
    ContinuousOn (Function.uncurry (Ux a (coeff L s u) (v+w))) (Icc L (2*L) ×ˢ univ) := by
  have hopen := hD.inter (exterior_open (shapeDomain e a))
  have hel : Helmholtz 1 (v+w) (D ∩ exterior (shapeDomain e a)) :=
    (hv.mono inter_subset_left).add (hw.pde.mono inter_subset_right) hopen
  have hcont : ContinuousOn (v+w) (D ∩ (shapeDomain e a)ᶜ) :=
    (hv.1.continuousOn.mono inter_subset_left).add (hw.trace.mono inter_subset_right)
  have hpos {x : ℝ} (hx : x ∈ Ioc 0 (2*L)) (t : ℝ) :
      pos a (coeff L s u) x t ∈ D ∩ exterior (shapeDomain e a) :=
    ⟨hwhere x (Ioc_subset_Icc_self hx) t,
      P_mem_exterior ha hab hL hb hs hsmall hi ho hx t⟩
  exact ⟨cylinder a hL.le hs u hcont
    (fun x hx t => ⟨hwhere x hx t, pos_mem_compl ha hab hL hb hs hsmall hi ho hx t⟩)
    hel hopen (fun x hx t => hpos (x := x) ⟨hx.1, hx.2.le⟩ t),
    Ux_collar a (coeff_shapeData hL.le s u) hs hel hopen hL.le
      (fun x hx t => hpos (x := x) ⟨hL.trans_le hx.1, hx.2⟩ t)⟩

/-- Physical Fourier ODE for an incident field defined only near the obstacle,
plus an actual outgoing response. -/
theorem local_physical {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : WarpCylinder.Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    {v w G : Field} (hD : IsOpen D)
    (hwhere : ∀ x ∈ Icc 0 (2*L), ∀ t, pos a (coeff L s u) x t ∈ D)
    (hv : Helmholtz 1 v D) (hw : Radiator 1 (shapeDomain e a) w G)
    (hzero : ∀ t, (v+w) (recoveredWall a (ev L 0 s) u t) = 0) :
    WallSolution.Physical L a s u (WallModes.mode (U a (coeff L s u) (v+w)))
      (WallModes.mode (Ux a (coeff L s u) (v+w))) := by
  have h := (local_cylinder ha hab hL hb hs hsmall hi ho hD hwhere hv hw).1
  apply h.physical hL hs
  intro t
  rw [U, pos, P_inner a hL.le u hs, hzero]

theorem local_terminal {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hL : 0 < L) (hb : a * Real.exp L = b) {u : ModeBanach.Space}
    (hs : 4 ≤ s) (hsmall : WarpCylinder.Small (2*L) s (coeff L s u)) {e : ℂ ≃ₜ ℂ}
    (hi : shapeWall e a = recoveredWall a (ev L 0 s) u)
    (ho : shapeWall e b = recoveredWall b (ev L L s) u)
    {v w G : Field} (hD : IsOpen D)
    (hwhere : ∀ x ∈ Icc 0 (2*L), ∀ t, pos a (coeff L s u) x t ∈ D)
    (hv : Helmholtz 1 v D) (hw : Radiator 1 (shapeDomain e a) w G)
    (hzero : ∀ t, (v+w) (recoveredWall a (ev L 0 s) u t) = 0)
    {z : StripEndpoint}
    (hz : StripPacked.endpoint s z =
      (fun n => WallModes.mode (U a (coeff L s u) (v+w)) n (2*L))) (K : ℕ) :
    WallSolution.Terminal L a s K u z (WallModes.mode (U a (coeff L s u) (v+w)))
      (WallModes.mode (Ux a (coeff L s u) (v+w))) := by
  obtain ⟨h, hc⟩ := local_cylinder ha hab hL hb hs hsmall hi ho hD hwhere hv hw
  refine h.terminal hL hs ?_ (by linarith : L < 2*L) hc hz K
  intro t
  rw [U, pos, P_inner a hL.le u hs, hzero]

theorem Ux_add (a : ℝ) (g : ℤ → ℂ) {v w G : Field} {H : Set ℂ}
    (hD : IsOpen D) (hv : Helmholtz 1 v D) (hw : Radiator 1 H w G)
    {x t : ℝ} (hvx : pos a g x t ∈ D) (hwx : pos a g x t ∈ exterior H) :
    Ux a g (v+w) x t = Ux a g v x t + Ux a g w x t := by
  have h := (hasD hv hD hvx).add (hasD hw.pde (exterior_open H) hwx)
  rw [Ux, h.fderiv]
  rfl


end FPW.WarpPullback

