import Rank2.Forest.Capacity

/-! A proposed position and its conditions. The position may be
temporary. At the last merge every affected site receives a fresh
alphabet value and every other site keeps its earlier value. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Component Palette

variable {m d n w h h' b : ℕ} {K J T : Type} [Field K]
    {P Q : Palette m J T K} {g : Gauge K} {x y z : Fin m → K}
    {B D U : Support m} {l r : List (Test (Key m J T))} {a : Fin d → K}

def Within (B : Support m) (x y : Fin m → K) := ∀ i, B i = false → x i = y i

section
omit [Field K]
theorem Within.refl (B : Support m) (x : Fin m → K) : Within B x x := fun _ _ => rfl

theorem Within.symm (h : Within B x y) : Within B y x := fun i hi => (h i hi).symm

theorem Within.trans (h : Within B x y) (k : Within B y z) : Within B x z :=
  fun i hi => (h i hi).trans (k i hi)

theorem Within.mono (h : Within B x y) (hb : Inside B D) : Within D x y := by
  intro i hi
  apply h i
  cases he : B i
  · rfl
  · rw [hb i he] at hi
    contradiction

theorem Within.range (h : Within B x y) : ∀ i, i ∉ Set.range (points B) → x i = y i :=
  fun i hi => h i (Bool.eq_false_iff.mpr fun he => hi ((points_cover B i).mp he))

end
theorem Within.patch (x : Fin m → K) (B : Support m) (y : Fin (count B) → K) :
    Within B x (Palette.patch x (points B) y) :=
  fun i hi => (patch_off (fun he => by rw [(points_cover B i).mpr he] at hi; contradiction)).symm

omit [Field K] in
theorem Within.paired {M : Support m}
    (h : Within B x y) (k : Within U x z)
    (hB : Inside B M) (hU : Inside U M) :
    Within M y z := (h.symm.mono hB).trans (k.mono hU)

theorem Within.patched_equal {t : Fin (count B) → K}
    (h : Within B x y) : Palette.patch x (points B) t = Palette.patch y (points B) t := by
  ext i
  by_cases hi : i ∈ Set.range (points B)
  · obtain ⟨j,rfl⟩ := hi
    rw [patch_site,patch_site]
  · rw [patch_off hi,patch_off hi,h.range _ hi]

def Chosen (B : Support m) (a : Fin d → K) (y : Fin m → K) :=
  ∀ i, B i = true → y i ∈ Set.range a

theorem Chosen.bounded (hw : Within B x y) (h : Chosen B a y)
    (ha : Stage.Bounded g b a) (hx : Stage.Bounded g h' x) :
    Stage.Bounded g (max h' b) y := by
  intro i
  cases hi : B i
  · rw [←hw i hi]
    exact (hx _).trans (le_max_left ..)
  · obtain ⟨j,hj⟩ := h i hi
    rw [←hj]
    exact (ha j).trans (le_max_right ..)

theorem chosen_patch (x : Fin m → K) {t : Fin (count B) → K} (ht : ∀ i, t i ∈ Set.range a) :
    Chosen B a (Palette.patch x (points B) t) := by
  intro i hi
  obtain ⟨j,rfl⟩ := (points_cover B i).mp hi
  rw [patch_site]
  exact ht j

theorem bounded_patch (B : Support m) {t : Fin (count B) → K} (ht : Stage.Bounded g h t)
    (hx : Stage.Bounded g h x) : Stage.Bounded g h (Palette.patch x (points B) t) := by
  intro i
  by_cases hi : i ∈ Set.range (points B)
  · obtain ⟨j,rfl⟩ := hi
    rw [patch_site]
    exact ht j
  · rw [patch_off hi]
    exact hx i

structure Offer (g : Gauge K) (b : ℕ) (P : Palette m J T K) (x : Fin m → K)
    (B : Support m) (l : List (Test (Key m J T))) (y : Fin m → K) : Prop where
  bounded : Stage.Bounded g b y
  scope : Within B x y
  endpoint : ∃ Q, Aligned P x Q y ∧ Clear Q.read l

theorem Offer.origin (h : Stage.Bounded g b x) (B : Support m) (he : Clear P.read l) :
    Offer g b P x B l x := ⟨h,Within.refl B x,P,Aligned.refl P x,he⟩

theorem Offer.mono (h : Offer g b P x B l y) (hu : Inside B U) : Offer g b P x U l y :=
  ⟨h.bounded,h.scope.mono hu,h.endpoint⟩

theorem Offer.rebase (h : Offer g b Q y B l z) (ha : Aligned P x Q y) (hw : Within B x y) :
    Offer g b P x B l z := by
  obtain ⟨R,hr,hc⟩ := h.endpoint
  exact ⟨h.bounded,hw.trans h.scope,R,ha.trans hr,hc⟩

theorem Offer.add (h : Offer g b P x B l y) (h' : Offer g b P x B r y) :
    Offer g b P x B (l++r) y := by
  obtain ⟨Q,hq,hc⟩ := h.endpoint
  obtain ⟨R,hr,hd⟩ := h'.endpoint
  rw [← hq.unique hr] at hd
  exact ⟨h.bounded,h.scope,Q,hq,clear_append.mpr ⟨hc,hd⟩⟩

theorem Offer.clear (h : Offer g b P x B l y) (ha : Aligned P x Q y) : Clear Q.read l := by
  obtain ⟨R,hr,hc⟩ := h.endpoint
  rwa [ha.unique hr]

end Rank2.Forest.Circuit
