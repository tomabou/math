import Rank2.Forest.AlignCode

/-!
# Combining two proposals
Only positions on the selected support are overwritten. In particular
a tentative step used for a short probe need not itself have small
absolute coordinates at the next permanent center.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Palette Component Run Code

variable {A D : Wire} {m d n v u : ℕ} {K J T : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {E : Engine d m J} {L : Capacity} {a : A K} {B : Support m}
    {P Q R : Palette m J T K} {x y t : Fin m → K} {z : Fin d → K} {Z : Code A (Point d)}
    {q r : Desk A m J T (count B)} {l k : List (Test (Key m J T))}
    {f f' : Code A (Point m)}

def Desk.baseBlend (E : Engine d m J) (Z : Code A (Point d)) (B : Support m) (u : ℕ)
    (q : Desk A m J T (count B)) (l : List (Test (Key m J T)))
    (r : Desk A m J T (count B)) (k : List (Test (Key m J T))) : Code A (Point m) :=
  .keep (Desk.align E Z u (points B) q l r k) ((q.pull .fst).masked (points B) .snd)

def Blended (g : Gauge K) (L : Capacity) (z : Fin d → K)
    (P : Palette m J T K) (x : Fin m → K) (B : Support m)
    (l : List (Test (Key m J T))) (t : Fin m → K) :=
  Offer g L.point P x B l t ∧ Chosen B z t

omit [DecidableEq K] in
theorem joined {f : Fin (count B) → K}
    (hq : Offer g L.point P x B l y)
    (hr : Offer g L.point P x B k t)
    (hP : Aligned P x Q y) (hR : Aligned P x R t)
    (hf : Outcome z (Q.openAt y (points B)) l (R.openAt t (points B)) k f)
    (hy : Stage.Bounded g L.point f) :
    Blended g L z P x B (l++k) (patch y (points B) f) := by
  have he := (hq.scope.symm.trans hr.scope).patched_equal (t := f)
  obtain ⟨U,hu,hi⟩ := Palette.holds _ hf.2.1
  obtain ⟨V,hv,hj⟩ := Palette.holds _ hf.2.2
  have ha : Aligned P x (Q.moved U) (patch y (points B) f) := hP.trans ⟨U,hu,rfl⟩
  have hb : Aligned P x (R.moved V) (patch t (points B) f) := hR.trans ⟨V,hv,rfl⟩
  rw [←he] at hb
  rw [←ha.unique hb] at hj
  exact ⟨⟨bounded_patch _ hy hq.bounded,hq.scope.trans (Within.patch y B f),_,ha,
    clear_append.mpr ⟨hi,hj⟩⟩,chosen_patch _ hf.1⟩

variable [Fintype J]

theorem Loaded.baseBlend (hq : Loaded g L n q a Q y (points B))
    (hr : Loaded g L v r a R t (points B))
    (hE : Rated E L) (hz : Alphabet g L Z a z)
    (hs : count B ≤ L.size) (hu : count B ≤ u) (hw : u ≤ L.length)
    (hl : weight l ≤ u) (hk : weight k ≤ u)
    (h₁ : Offer g L.point P x B l y) (h₂ : Offer g L.point P x B k t)
    (hP : Aligned P x Q y) (hR : Aligned P x R t) :
    Runs g (Desk.baseBlend E Z B u q l r k) a (Blended g L z P x B (l++k))
      (L.tax u + m*4) L.peak := by
  have he := hq.suited.align hr.suited hE hz hs hu hw hl hk (h₁.clear hP) (h₂.clear hR)
  refine (Runs.bind (v := m*4) (b := L.height) he ?_).weaken le_rfl
    (max_le le_rfl hE.height_le)
  intro f hf
  have hy : Stage.Bounded g L.point f := fun i => (hf.bounded hz.grid i).trans hE.alpha_le
  have ht : Cost g (.snd : Code (Both A (Point (count B))) _) (a,f) f 0 L.height :=
    Cost.snd a (fun i => (hy i).trans hE.point_le)
  have hu := (hq.desk.before (B := Point (count B)) f).masked (points B) ht
  exact ⟨_,hu.run,joined h₁ h₂ hP hR hf hy⟩

def Desk.blend (E : Engine d m J) (Z : Code A (Point d)) (B : Support m) (u : ℕ)
    (q : Desk A m J T (count B))
    (l k : List (Test (Key m J T))) (f f' : Code A (Point m)) : Code A (Point m) :=
  let G := E.jump (count B)
  .keep (q.slide (points B) f G)
    (.keep ((q.pull .fst).slide (points B) (.seq .fst f') G)
      (Desk.baseBlend E (.seq .fst (.seq .fst Z)) B u
        (q.landed.pull .fst) l (q.pull .fst).landed k))

def blendW (L : Capacity) (s u : ℕ) := 2*((s+1)*L.rate) + L.tax u + 4*L.rate

theorem blendW_le (hs : v ≤ u) : blendW L v u ≤ 7*((u+1)*L.rate) := by
  have ht : L.tax u ≤ (u+1)*L.rate := min_le_left _ _
  have hm := Nat.mul_le_mul_right L.rate (Nat.add_le_add_right hs 1)
  have hz : L.rate ≤ (u+1)*L.rate := by rw [Nat.succ_mul]; omega
  unfold blendW
  omega

theorem Loaded.blend (hq : Loaded g L (n+1) q a P x (points B))
    (hE : Rated E L) (hz : Alphabet g L Z a z)
    (hs : count B ≤ L.size) (hu : count B ≤ u) (hw : u ≤ L.length)
    (hl : weight l ≤ u) (hk : weight k ≤ u)
    (h₁ : Offer g L.point P x B l y) (h₂ : Offer g L.point P x B k t)
    (hf : Cost g f a y 0 L.height) (hf' : Cost g f' a t 0 L.height) :
    Runs g (Desk.blend E Z B u q l k f f') a (Blended g L z P x B (l++k))
      (blendW L (count B) u) L.peak := by
  obtain ⟨Q,hP,_⟩ := h₁.endpoint
  obtain ⟨R,hR,_⟩ := h₂.endpoint
  obtain ⟨b,hb,hq'⟩ := hq.slide hE hs hf h₁.bounded hP h₁.scope.range
  have ht : Cost g (.seq .fst f') (a,b) t 0 L.height :=
    ⟨(seq_meets (show Meets (Code.fst.run (height g) (a,b)) a 0 0 from
      ⟨rfl,le_rfl,le_rfl⟩) hf'.run).weaken le_rfl (by omega),hf'.low⟩
  obtain ⟨c,hc,hr⟩ := (hq.before (D := Landing m (count B) J) b).slide
    hE hs ht h₂.bounded hR h₂.scope.range
  have hz' := (hz.before (D := Landing m (count B) J) b).before (D := Landing m (count B) J) c
  have he := (hq'.before (D := Landing m (count B) J) c).baseBlend hr hE hz'
    hs hu hw hl hk h₁ h₂ hP hR
  exact (Runs.after hb (Runs.after hc he)).weaken (by
    have := hE.affordable
    unfold blendW
    omega) (by omega)

end Rank2.Forest.Circuit
