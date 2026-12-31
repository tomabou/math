import Rank2.Internal.Exam

/-! When all external probes pass, the first vertex owns every
maximal side left inside the current part. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {m w h n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {x : D K} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {p : Priority G} {i z u o : Fin m} {P X : Set (Fin m)}
    {σ : Fin m → Fin m} {q : Query D m} {c : Program D m}

def accept (c : Program D m) : Code (Branch D m) (Track m) :=
  let i : SelectV (Branch D m) m := .seq (.seq .snd .fst) .fst
  let z : SelectV (Branch D m) m := .seq (.seq .snd .fst) .snd
  let r : Code (Branch D m) (Request D m) := .fst
  let o := (r.seq .snd).seq .fst
  let P := ((r.seq .snd).seq .snd).seq .fst
  let pair := ((emptyMask m).write z (.flag true)).write i (.flag true)
  let child := (r.seq .fst).pair (i.pair ((P.write i (.flag false)).pair pair))
  .write (child.seq c) i o

theorem Valid.accept (hq : Valid g q x G w h) (hc : Solves g c x p σ w h n)
    (hp : p.Base i z P) (hs : G.Split P)
    (ho : o ∉ P) (hn : P.ncard ≤ n+1) (X : Set (Fin m)) (u : Fin m) :
    ∃ f, Works p o P f ∧
      Cost g (accept c) (request x p σ o P X,report i z false u ∅) f
        (m*3+7+bill m w (P \ {i}).ncard (insert i ({z} : Set (Fin m))).ncard) h := by
  let data : Branch D m K := (request x p σ o P X,report i z false u ∅)
  have hd := Peek.fst (A := Request D m) (B := Report m) g (request x p σ o P X)
    (report i z false u ∅)
  have hr := Peek.snd (A := Request D m) (B := Report m) g (request x p σ o P X)
    (report i z false u ∅)
  have hi := hr.left.left.cost (h := 0) trivial
  have hz := hr.left.right.cost (h := 0) trivial
  have howner := hd.right.left.cost (h := 0) trivial
  have hw := hd.left.cost (hq.world p σ)
  have hm := hd.right.right.left.cost (low_mask g P)
  have hf := hm.set hi (Cost.flag g (A := Branch D m) data false)
  change Cost (A := Branch D m) (B := Mask m) g _ _ (Function.update (included P) i false) _ _ at hf
  rw [erase_mask] at hf
  have ht := Cost.flag g (A := Branch D m) data true
  have he := ((empty_ok g (D := Branch D m) data m).set hz ht).set hi ht
  change Cost (A := Branch D m) (B := Mask m) g _ _
    (Function.update (Function.update (included ∅) z true) i true) _ _ at he
  rw [write_mask,write_mask,show insert z (∅ : Set (Fin m)) = {z} by ext; simp] at he
  have harg := hw.pair (hi.pair (hf.pair he))
  have hsz := drop_card hp.mem
  obtain ⟨f,hf,hcost⟩ := hc i (P \ {i}) (insert i {z}) (by omega)
    (fun he => he.2 rfl) (fun he => hp.avoids he.1) (shift_pending hp hs)
  have hworks : Works p i (P \ {i}) (Function.update f i o) :=
    hf.congr (fun y hy => Function.update_of_ne hy.2 ..)
  exact ⟨_,hworks.add hp hs ho (Function.update_self ..),
    ((harg.seq hcost).set hi howner).weaken (by omega) (by omega)⟩

end Rank2.Internal.Cut

