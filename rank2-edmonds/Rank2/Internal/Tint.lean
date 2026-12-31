import Rank2.Internal.Query

/-! One ordered pass computes the cut-preserving colors. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Frag

variable {m w h k : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D E : Wire} {x : D K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {i z u v : Fin m} {P X S : Set (Fin m)}
    {σ : Fin m → Fin m} {q : Query D m}

def tint (p : Priority G) (i z u : Fin m) (P S : Set (Fin m)) : Set (Fin m) :=
  {v ∈ P | G.Fits i z v u ∧ (Exposed G z u v ∨ p.parent v ∈ S)}

def dyed (p : Priority G) (i z u : Fin m) (P S : Set (Fin m)) (v : Fin m) :
    Set (Fin m) := {x | (x = v ∧ v ∈ tint p i z u P S) ∨ (x ≠ v ∧ x ∈ S)}

theorem dyed_mask (p : Priority G) (i z u : Fin m) (P S : Set (Fin m)) (v : Fin m) :
    Function.update (included S) v (included (tint p i z u P S) v) =
    included (dyed p i z u P S v) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  by_cases hx : x = v
  · subst x; simp [dyed]
  · simp [dyed,hx]

structure Fresh (p : Priority G) (i z u : Fin m) (P S : Set (Fin m)) (k : ℕ) : Prop where
  rule : ∀ v, v ∈ S ↔ p.rank v < k ∧ v ∈ tint p i z u P S

theorem Fresh.empty (p : Priority G) (i z u : Fin m) (P : Set (Fin m)) :
    Fresh p i z u P ∅ 0 := ⟨fun _ => by simp⟩

theorem Fresh.add (h : Fresh p i z u P S k) (hp : p.root ∉ P) (hv : p.rank v = k) :
    Fresh p i z u P (dyed p i z u P S v) (k+1) := by
  constructor
  intro x
  have hh (hx : p.rank x < k+1) : x ∈ tint p i z u P (dyed p i z u P S v) ↔
      x ∈ tint p i z u P S := by
    simp only [tint,Set.mem_ofPred_eq]
    refine and_congr_right (fun hy => ?_)
    have hm := (p.step x (show x ≠ p.root from fun e => hp (e ▸ hy))).1
    have hn : p.parent x ≠ v := fun e => by rw [e,hv] at hm; omega
    simp [dyed,hn]
  by_cases he : x = v
  · subst x
    have ht : p.rank v < k+1 := by omega
    rw [and_iff_right ht,hh ht]
    simp [dyed]
  have hn : p.rank x ≠ k := fun e => he (p.inj (e.trans hv.symm))
  have hx : x ∈ dyed p i z u P S v ↔ x ∈ S := by simp [dyed,he]
  rw [hx]
  rw [h.rule]
  change _ ↔ _ ∧ x ∈ tint p i z u P (dyed p i z u P S v)
  by_cases ht : p.rank x < k+1
  · rw [hh ht]
    exact and_congr_left' (by omega)
  simp [ht,show ¬p.rank x < k by omega]

theorem Fresh.done (h : Fresh p i z u P S m) (ho : Ordered p σ) :
    Colors p i z u P S := by
  refine ⟨fun x hx => ((h.rule x).mp hx).2.1,?_⟩
  intro v hv
  rw [h.rule,and_iff_right (rank_lt ho v)]
  exact and_iff_right hv

abbrev World (D : Wire) (m : ℕ) :=
  Both D (Both (Edges m) (Both (Track m) (Track m)))

def world (x : D K) (p : Priority G) (σ : Fin m → Fin m) : World D m K :=
  (x,adj G,σ,p.parent)

theorem Valid.world (hq : Valid g q x G w h) (p : Priority G) (σ : Fin m → Fin m) :
    Low g h (World D m) (world x p σ) :=
  ⟨hq.low,fun _ _ => trivial,fun _ => trivial,fun _ => trivial⟩

abbrev Paint (D : Wire) (m : ℕ) :=
  Both (World D m) (Both (PairV m) (Both (AddrV m) (Mask m)))

def paint (x : D K) (p : Priority G) (σ : Fin m → Fin m) (i z u : Fin m)
    (P : Set (Fin m)) : Paint D m K := (world x p σ,(i,z),u,included P)

def color (q : Query D m) (t : Fin m) : Code (Both (Paint D m) (Mask m)) (Mask m) :=
  let h₀ : Code (Both (Paint D m) (Mask m)) (World D m) := .seq .fst .fst
  let izu : Code (Both (Paint D m) (Mask m)) (Both (PairV m) (Both (AddrV m) (Mask m))) :=
    .seq .fst .snd
  let i := (izu.seq .fst).seq .fst
  let z := (izu.seq .fst).seq .snd
  let u := (izu.seq .snd).seq .fst
  let P := (izu.seq .snd).seq .snd
  let v := (((h₀.seq .snd).seq .snd).seq .fst).atIdx t
  let s := (((h₀.seq .snd).seq .snd).seq .snd).read v
  let e := ((h₀.seq .snd).seq .fst).read v
  .write .snd v (both (P.read v) (both (ask q (h₀.seq .fst) i z v u)
    (either (either (e.read z) (e.read u)) (.read .snd s))))

theorem Valid.color (hq : Valid g q x G w h)
    (p : Priority G) (σ : Fin m → Fin m) (i z u : Fin m) (P S : Set (Fin m)) (t : Fin m) :
    Cost g (color q t) (paint x p σ i z u P,included S)
      (included (dyed p i z u P S (σ t))) (w+50) h := by
  have a := Peek.fst (A := Paint D m) (B := Mask m) g (paint x p σ i z u P) (included S)
  have b := Cost.snd (A := Paint D m) (B := Mask m) (paint x p σ i z u P) (low_mask g S)
  have ha := a.left.left.cost hq.low
  have hi := a.right.left.left.cost (h := 0) trivial
  have hz := a.right.left.right.cost (h := 0) trivial
  have hu := a.right.right.left.cost (h := 0) trivial
  have hp := a.right.right.right.cost (low_mask g P)
  have hv := (a.left.right.right.left.cost (low_track g σ)).get t
  have hs := (a.left.right.right.right.cost (low_track g p.parent)).read hv
  have he := (a.left.right.left.cost (low_adj g G)).read hv
  have h₁ := (Tests.make (he.read hz) (mem_adj (G := G) (v := σ t) (u := z))).either
    (Tests.make (he.read hu) (mem_adj (G := G) (v := σ t) (u := u)))
  have h₂ := h₁.either (read_mask b hs)
  have h₃ := hq.ask ha (hi.weaken (by decide) le_rfl) (hz.weaken (by decide) le_rfl)
    (hv.weaken (by decide) le_rfl) (hu.weaken (by decide) le_rfl)
  have h₄ := (read_mask hp hv).both (h₃.both h₂)
  have h₅ := b.set hv (h₄.flag _ (mem_included (tint p i z u P S) (σ t)))
  change Cost (A := Both (Paint D m) (Mask m)) (B := Mask m) g _ _
    (Function.update (included S) (σ t) (included (tint p i z u P S) (σ t))) _ _ at h₅
  rw [dyed_mask] at h₅
  exact h₅.weaken (by omega) (by omega)

end Rank2.Internal.Cut

