import GMP.Panels.CutAgenda

/-!
# One actual permission update for the whole board
-/

namespace GMP.Panels.Cuts

open GMP.Cost Dispatch Colors

variable {S : Type} {n i : ℕ} (q : Directory S)

def notify (z : Agenda S × ℕ × Date) : Run (Agenda S) :=
  let a := z.1
  let d := z.2.2
  Cost.bind (Cost.read a.1.1 z.2.1 (0,0,0,0)) fun head =>
  let p := (head.1,head.2.1,d.2,d.1)
  Cost.bind (frame (events q)
    ((z.2.1,a.1.1),((p,head.2.2),a.1.2),a.2)) fun t =>
  let y := t.2.1.1
  let u := edit ((t.2.1.2,t.2.2),t.1.2) t.1.1 (y.1.1,y.1.2.1,y.2)
  (((u.1.2,u.1.1.1),u.1.1.2),u.2)

theorem notify_checked : Checked Bit (notify q) := by
  certify_cost [Checked.frame (W := ℕ × Roster) (events_checked q)]

variable {q} {C : Catalog q n} {F : Forest} {G : Scheme F} {f : Map n}
  {D : Dates} {k : Date} {r : Roster} {s : Slots} {a : Domain S} {v u : Mark n}

structure StateOK (C : Catalog q n) (G : Scheme F) (f : Map n) (D : Dates)
    (u : Mark n) (z : Agenda S) : Prop where
  layout : z.1.2.1 = F.records
  ready : Ready C F f u z.2
  packed : Scheduled G D z.1.1 z.1.2.2
  live : Due G D z.2.1

def escrow (C : Catalog q n) (G : Scheme F) (D : Dates) (u : Mark n) (z : Agenda S) :=
  banked G D + bank C u z.2

theorem notify_eq (q : Directory S) {h : Clock} (F : Forest) (s : Slots) (a : Domain S)
    (G : Scheme F) (d : Date) (look : r[i]? = some (G.lo i,G.hi i,h)) :
    let t := events q (stage F (current (G.lo i) (G.hi i) d) h s a)
    let y := t.1.1.1
    let v := r.setIfInBounds i (y.1.1,y.1.2.1,y.2)
    notify q (((r,F.records,s),a),i,d) = (((v,t.1.1.2),t.1.2),t.2+4) := by
  simp only [notify,Cost.bind,Cost.read,look,Option.getD_some,frame,edit,Cost.write,
    stage,current,Prod.mk.injEq,true_and]
  omega

theorem StateOK.notify {z : Agenda S} (h : StateOK C G f D u z)
    (inside : i < G.count) (adv : Advance F (G.ids i) (D i) k) :
    let t := Cuts.notify q (z,i,k)
    let D' := Function.update D i k
    ∃ v, StateOK C G f D' v t.1 ∧ Effect C F f u v z.2 t.1.2 ∧
      t.2 + escrow C G D' v t.1 ≤ escrow C G D u z + 35 := by
  obtain ⟨⟨r,c,s⟩,a⟩ := z
  have eq : c = F.records := h.layout
  subst c
  obtain ⟨y,look,window⟩ := h.packed.slot _ inside
  have record := window.update (G.proper _ inside) h.ready adv
  obtain ⟨v,eff,pay⟩ := record.charge
  have fixed := record.facts
  have cal := h.packed.update inside record.external (k := k) record.window
  have due := h.live.update inside adv record.hidden
  rw [notify_eq q F s a G k look]
  rw [fixed.1]
  refine ⟨v,⟨fixed.2,eff.ready,cal,due⟩,eff,?_⟩
  have before := banked_update G D k inside
  simp only [escrow,price,current] at before pay ⊢
  omega

end GMP.Panels.Cuts
