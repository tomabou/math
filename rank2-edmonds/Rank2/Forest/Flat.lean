import Rank2.Prime.TreeOrder
import Rank2.Internal.Level

/-! In the balanced branch, a witness is an isolated nonzero
skew defect in the union of two child–parent pairs.  Conversely,
if no such witness exists the energy identity vanishes globally. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime.Flat
open Internal Scan

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K}
    {s : Support m} {i j k l o : Fin m} {τ : Fin m → Fin m} {μ : Fin m → ℕ}

def Link (τ : Fin m → Fin m) (o i j : Fin m) :=
  (i ≠ o ∧ τ i = j) ∨ (j ≠ o ∧ τ j = i)

theorem edge (hw : Standard W) (hp : Planted W o τ μ) (he : Link τ o i j) :
    Edge W i j := by
  rcases he with ⟨hi,rfl⟩|⟨hj,rfl⟩
  · exact (hp.step i hi).2
  exact hw.back (hp.step j hj).2

theorem connected (hp : Planted W o τ μ) (i j : Fin m) :
    ∃ n, Rect.Steps (Link τ o) n i j := by
  have hh : ∃ n, Rect.Steps (Link τ o) n i o :=
    hp.rise (P := fun i => ∃ n, Rect.Steps (Link τ o) n i o)
      ⟨0,rfl⟩ (fun i hi ⟨n,h⟩ => ⟨n+1,τ i,.inl ⟨hi,rfl⟩,h⟩) i
  exact hp.rise (P := fun j => ∃ n, Rect.Steps (Link τ o) n i j) hh
    (fun j hj ⟨n,h⟩ => ⟨n+1,h.append (.inr ⟨hj,rfl⟩)⟩) j

def Error (W : Cells m K) (i j k l : Fin m) :=
  Edge W i k ∧ Edge W l j ∧ skewDefect W i l = 0 ∧ skewDefect W k j = 0 ∧
    skewDefect W k l = 0 ∧ skewDefect W i j ≠ 0

theorem level (hw : Standard W) (hb : Balanced W) : Rect.Level W :=
  fun i j => (hw.defect_eq i j).trans (hb i j)

theorem zero (hw : Standard W) (he : Edge W i j) : skewDefect W i j = 0 := by
  simp [skewDefect,hw.clean,hw.opp i j he]

theorem Error.reject (hw : Standard W) (hb : Balanced W) (he : Error W i j k l)
    (hm : Mute W s) (hi : s i = true) (hj : s j = true) (hk : s k = true) (hl : s l = true) :
    False := by
  have hs : Rect.quartet i k l j ≤ s := by
    intro p
    cases e : Rect.quartet i k l j p
    · simp
    apply le_of_eq
    symm
    rcases (Rect.mem_quartet ..).mp e with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨a,C,b,F,G,hf,hv,rfl⟩ := hm.mono hs
  obtain ⟨e,f,u,v,w,h⟩ := he
  have hd := level hw hb
  have hz := hd.isolate (zero hw e) (zero hw f) u v w
  apply h
  apply hz.cancel (hf.restrict _) hv (hd i j) (hd j i)
    (by simp) (by simp) (k := k) (l := l) (by simp) (by simp)
  · rw [hf.hit C rfl rfl]
    exact e
  rw [hf.hit C rfl rfl]
  exact hw.back f

def issue (W : Cells m K) (τ : Fin m → Fin m) (a : Scan.Index m) :=
  let f := pick τ a
  let t := a.2.2
  Error W (f t.1) (f t.2.1) (f t.2.2.1) (f t.2.2.2)

theorem covered (h : ∀ a, ¬issue W τ a) (e : Link τ o i k) (f : Link τ o l j) :
    ¬Error W i j k l := by
  have h' (x y : Fin m) (hi : i ∈ cover τ x y) (hj : j ∈ cover τ x y)
      (hk : k ∈ cover τ x y) (hl : l ∈ cover τ x y) : ¬Error W i j k l := by
    obtain ⟨a,rfl⟩ := found τ x y hi
    obtain ⟨b,rfl⟩ := found τ x y hj
    obtain ⟨c,rfl⟩ := found τ x y hk
    obtain ⟨d,rfl⟩ := found τ x y hl
    exact h (x,y,a,b,c,d)
  rcases e with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rcases f with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact h' i l (by simp [cover]) (by simp [cover]) (by simp [cover]) (by simp [cover])
  · exact h' i j (by simp [cover]) (by simp [cover]) (by simp [cover]) (by simp [cover])
  · exact h' k l (by simp [cover]) (by simp [cover]) (by simp [cover]) (by simp [cover])
  exact h' k j (by simp [cover]) (by simp [cover]) (by simp [cover]) (by simp [cover])

theorem sound (hw : Standard W) (hb : Balanced W) (hp : Planted W o τ μ)
    (h : ∀ a, ¬issue W τ a) : Sound W := by
  intro a C b F G hf he
  refine hf.vanishes ?_ 0
  rw [he]
  refine ⟨fun i _ => hw.loop i,fun i j _ _ => hw.skew i j,fun i j _ _ => level hw hb i j,?_⟩
  intro i j _ _
  obtain ⟨n,hn⟩ := connected hp i j
  refine hn.rectangles (R := fun p q => skewDefect W p q = 0)
    (by simp [skewDefect]) (fun _ _ he => zero hw (edge hw hp he)) ?_
  intro x y u v e f r t w
  by_contra hv
  exact covered h e f ⟨edge hw hp e,edge hw hp f,r,t,w,hv⟩

end Rank2.Prime.Flat

