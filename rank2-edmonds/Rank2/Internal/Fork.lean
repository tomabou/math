import Rank2.Internal.Combine

/-! The two recursively solved subparts share the old marker and
the untested mask. No old successfully tested vertex is rescanned. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {m w h n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D E : Wire} {x : D K} {y : E K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {i z u o : Fin m} {P X Y S T : Set (Fin m)}
    {σ f f' : Fin m → Fin m} {q : Query D m} {c : Program D m}
    {ctx : Code E (World D m)} {owner exit : SelectV E m} {l r a : Code E (Mask m)}

def fork (c : Program D m) (ctx : Code E (World D m)) (owner exit : SelectV E m)
    (a l r : Code E (Mask m)) : Code E (Track m) :=
  .keep (.pair (enter c ctx owner exit a l r) (enter c ctx owner exit a r l)) (blend l)

def branches (m w : ℕ) (P S Y : Set (Fin m)) (z : Fin m) :=
  bill m w S.ncard (remain P Y S z).ncard +
  bill m w (P \ S).ncard (remain P Y (P \ S) z).ncard

theorem Solves.fork (hc : Solves g c x p σ w h n) (hk : Cost g ctx y (world x p σ) 0 h)
    (ho : Cost g owner y o 0 0) (hz : Cost g exit y z 0 0) (hy : Low g h E y)
    (ha : Cost g a y (included Y) 0 0) (hl : Cost g l y (included S) 0 0)
    (hr : Cost g r y (included (P \ S)) 0 0) (hn : P.ncard ≤ n+1)
    (ho' : o ∉ P) (hp : p.root ∉ P) (hY : Pending G P (insert z Y))
    (hs : Separates G P S) :
    ∃ f, Works p o P f ∧ Cost g (Cut.fork c ctx owner exit a l r) y f
      (m*23+4+branches m w P S Y z) h := by
  have he : P \ (P \ S) = S := by
    ext x
    have := @hs.sub x
    simp only [Set.mem_sdiff]
    tauto
  have h₁ := hY.child hs.sub
  have h₂ := hY.child (Set.sdiff_subset (t := S))
  unfold remain at h₂
  rw [he] at h₂
  obtain ⟨ha',hb',he'⟩ := split_size hs
  obtain ⟨f,hf,hf'⟩ := hc.enter hk ho hz ha hl hr (by omega)
    (fun h' => ho' (hs.sub h')) (fun h' => hp (hs.sub h')) h₁
  obtain ⟨d,hd,hd'⟩ := hc.enter hk ho hz ha hr hl (by omega)
    (fun h' => ho' h'.1) (fun h' => hp h'.1) h₂
  unfold branches remain
  rw [he]
  exact ⟨_,mixed_works hs hf hd,
    ((hf'.pair hd').keep (blend_ok hl hy f d)).weaken (by omega) (by omega)⟩

abbrev Division (D : Wire) (m : ℕ) := Both (Branch D m) (Mask m)
abbrev SplitView (D : Wire) (m : ℕ) := Both (Division D m) (Mask m)

def divide (c : Program D m) : Code (Division D m) (Track m) :=
  let P : Code (Division D m) (Mask m) := .seq (.seq (.seq (.seq .fst .fst) .snd) .snd) .fst
  let h : Code (SplitView D m) (Branch D m) := .seq .fst .fst
  let ctx := (h.seq .fst).seq .fst
  let o := ((h.seq .fst).seq .snd).seq .fst
  let z := ((h.seq .snd).seq .fst).seq .snd
  let Y := (((h.seq .snd).seq .snd).seq .snd).seq .snd
  .keep (difference P .snd) (fork c ctx o z Y (.seq .fst .snd) .snd)

theorem Valid.divide (hq : Valid g q x G w h) (hc : Solves g c x p σ w h n)
    (hp : p.Base i z P) (ho : o ∉ P) (hn : P.ncard ≤ n+1)
    (hY : Pending G P (insert z Y)) (hs : Separates G P S)
    (X : Set (Fin m)) (u : Fin m) :
    ∃ f, Works p o P f ∧ Cost g (divide c)
      ((request x p σ o P X,report i z true u Y),included S) f
      (m*33+4+branches m w P S Y z) h := by
  let b : Branch D m K := (request x p σ o P X,report i z true u Y)
  have h₁ := Peek.fst (A := Branch D m) (B := Mask m) g b (included S)
  have h₂ := Cost.snd (A := Branch D m) (B := Mask m) b (low_mask g S)
  have hm := h₁.left.right.right.left.cost (low_mask g P)
  have hd := difference_ok hm h₂
  have h₃ := Peek.fst (A := Division D m) (B := Mask m) g (b,included S) (included (P \ S))
  have h₄ := Cost.snd (A := Division D m) (B := Mask m) (b,included S) (low_mask g (P \ S))
  have hy : Low g h (SplitView D m) ((b,included S),included (P \ S)) :=
    ⟨⟨⟨hq.request_low p σ o P X,⟨trivial,trivial⟩,trivial,trivial,fun _ => trivial⟩,
      fun _ => trivial⟩,fun _ => trivial⟩
  obtain ⟨f,hf,hf'⟩ := hc.fork (z := z) (o := o) (h₃.left.left.left.cost (hq.world p σ))
    (h₃.left.left.right.left.cost (h := 0) trivial)
    (h₃.left.right.left.right.cost (h := 0) trivial) hy
    (h₃.left.right.right.right.right.cost (low_mask g Y))
    (h₃.right.cost (low_mask g S)) h₄ hn ho hp.avoids hY hs
  exact ⟨f,hf,(hd.keep hf').weaken (by omega) (by omega)⟩

end Rank2.Internal.Cut

