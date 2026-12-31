import Rank2.Internal.Accept

/-! Build the two child requests from their masks. Their owner
vectors are merged by one pass. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Frag

variable {m w h n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D E : Wire} {x : D K} {y : E K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {i z u o : Fin m} {P X Y S T : Set (Fin m)}
    {σ f f' : Fin m → Fin m} {q : Query D m} {c : Program D m}
    {ctx : Code E (World D m)} {owner exit : SelectV E m} {l r a : Code E (Mask m)}

def difference (l r : Code E (Mask m)) : Code E (Mask m) :=
  .tab (fun i => both (l.atIdx i) (opposite (r.atIdx i)))

theorem difference_ok (hl : Cost g l y (included S) 0 0) (hr : Cost g r y (included T) 0 0) :
    Cost g (difference l r) y (included (S \ T)) (m*10) 0 :=
  tab_mask (w := 8) (fun i => (at_mask hl i).both (at_mask hr i).opposite)

def attach (l r : Code E (Mask m)) (exit : SelectV E m) : Code E (Mask m) :=
  .write (.tab (fun i => either (l.atIdx i) (r.atIdx i))) exit (.flag true)

theorem attach_ok (hl : Cost g l y (included S) 0 0) (hr : Cost g r y (included T) 0 0)
    (hz : Cost g exit y z 0 0) :
    Cost g (attach l r exit) y (included (insert z (S ∪ T))) (m*8+2) 0 := by
  have hh := tab_mask (S := S ∪ T) (fun i => (at_mask hl i).either (at_mask hr i))
  rw [← write_mask]
  exact hh.set hz (Cost.flag g y true)

def enter (c : Program D m) (ctx : Code E (World D m)) (owner exit : SelectV E m)
    (a l r : Code E (Mask m)) : Code E (Track m) :=
  .seq (.pair ctx (.pair owner (.pair l (attach a r exit)))) c

theorem Solves.enter (hc : Solves g c x p σ w h n) (hk : Cost g ctx y (world x p σ) 0 h)
    (ho : Cost g owner y o 0 0) (hz : Cost g exit y z 0 0)
    (ha : Cost g a y (included Y) 0 0) (hl : Cost g l y (included S) 0 0)
    (hr : Cost g r y (included T) 0 0) (hn : S.ncard ≤ n)
    (ho' : o ∉ S) (hp : p.root ∉ S) (hy : Pending G S (insert z (Y ∪ T))) :
    ∃ f, Works p o S f ∧ Cost g (Cut.enter c ctx owner exit a l r) y f
      (m*8+2+bill m w S.ncard (insert z (Y ∪ T)).ncard) h := by
  obtain ⟨f,hf,ht⟩ := hc o S _ hn ho' hp hy
  have hh := attach_ok ha hr hz
  exact ⟨f,hf,((hk.pair (ho.pair (hl.pair hh))).seq ht).weaken (by omega) (by omega)⟩

def blend (l : Code E (Mask m)) : Code (Both E (Both (Track m) (Track m))) (Track m) :=
  .tab (fun i => .cond (.atIdx (.seq .fst l) i)
    (.atIdx (.seq .snd .fst) i) (.atIdx (.seq .snd .snd) i))

def mixed (S : Set (Fin m)) (f f' : Fin m → Fin m) (i) :=
  if included S i then f i else f' i

theorem blend_ok (hl : Cost g l y (included S) 0 0) (hy : Low g h E y) (f f' : Fin m → Fin m) :
    Cost g (blend l) (y,f,f') (mixed S f f') (m*7) h := by
  have hd := Cost.fst (B := E) (D := Both (Track m) (Track m)) hy (f,f')
  have ht := Peek.snd (A := E) (B := Both (Track m) (Track m)) g y (f,f')
  have hs := hd.seq hl
  have h₁ := ht.left.cost (low_track g f)
  have h₂ := ht.right.cost (low_track g f')
  refine tab_track (w := 5) (fun i => ?_)
  have ht' := at_mask hs i
  unfold mixed
  split
  · next he => exact (ht'.pos ((mem_included ..).mp he) (h₁.get i)).weaken le_rfl (by omega)
  · next he => exact (ht'.neg ((mem_included ..).not.mp he) (h₂.get i)).weaken le_rfl (by omega)

theorem mixed_works (hs : Separates G P S) (hl : Works p o S f) (hr : Works p o (P \ S) f') :
    Works p o P (mixed S f f') := by
  have hl' := hl.congr (f' := mixed S f f') (fun _ hx => by
    rw [mixed,ite_eq_left ((mem_included ..).mpr hx)])
  have hr' := hr.congr (f' := mixed S f f') (fun _ hx => by
    rw [mixed,ite_eq_right ((mem_included ..).not.mpr hx.2)])
  have he := Set.union_sdiff_cancel hs.sub
  have hd : Disjoint S (P \ S) := Set.disjoint_left.mpr (fun _ h h' => h'.2 h)
  have hh := hl'.join hr' hd (fun U hu => hs.respect U (he ▸ hu))
  rwa [he] at hh

end Rank2.Internal.Cut

