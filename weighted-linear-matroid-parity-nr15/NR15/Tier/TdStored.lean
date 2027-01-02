import NR15.Tier.TdLink
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}

theorem Two.fuse (v : Two w i j m) :
    Save.Fused w.guide (w.guide.toHead j) ↔ m.1 = 2 ∧ m.2 = 0 := by
  have l : w.guide.stage.level (w.guide.toHead j).val = m.1 :=
    (w.guide.stage.common j).trans v.leg
  rw [Save.Fused,l]
  refine and_congr_right fun _ => ⟨fun q => v.right.symm.trans (q _ rfl).2,?_⟩
  intro e k b
  have y : w.guide.stage.pin i = w.guide.stage.pin k :=
    congrArg Subtype.val (v.edge.symm.trans b.symm)
  have u : R.ofAxis k = R.ofAxis i := v.own _ (w.guide.group.mp (w.guide.joined.mp y))
  have p : Wedge.home (startHubs R x.1.1) k = (w.guide.toHead j).val :=
    ((congrArg R.hub u).trans v.twin.left).trans v.face.symm
  refine ⟨p,?_⟩
  rcases v.twin.only k u with rfl|rfl
  · exact v.left
  exact v.right.trans e

def revise (j i : ℕ) (data : Data F) (y : Pile F) (m : Mode F) (d : ℕ) :=
  if m.1 = 2 ∧ m.2 = 0 then y.resize (longer y.1 d)
  else if m.1 = 2 then y.add d i m.2 data j
  else if m.1 = 1 then y.resize (y.1-d) else y

theorem Two.store (v : Two w i j m) :
    w.stored j = revise j.val i.val x.1.1.1.1 (piles n x j) m (elapsed x) := by
  have p : Wedge.home (startHubs R x.1.1) j = i :=
    (congrArg R.hub v.twin.right).trans v.twin.left
  unfold Look.stored Save.record Save.update revise
  simp only [v.fuse,v.right,v.leg,p]

theorem revise_winding (k l : ℕ) (data : Data F) (y : Pile F)
    (m : Mode F) (d : ℕ) (b : 0 < d) (e : m.1 ≤ 2) (a : coil s = winding y) :
    carry s m d = winding (revise k l data y m d) := by
  unfold carry revise
  rw [a]
  have u (r : ℕ) : winding (y.resize r) = (r,if r = 0 then 0 else y.top.2.2.1) := rfl
  have z : winding (y.add d l m.2 data k) = (d,m.2) := by
    unfold winding
    rw [Pile.top_add];simp [Pile.add,b.ne']
  simp only [apply_ite winding,u,z]
  simp only [winding,longer]
  split_ifs <;> first | rfl | omega | simp [*] <;> try omega
  all_goals grind

theorem Two.coiled (v : Two w i j m) (u : Tight n x) (a : Coiled x j s) :
    Coiled (hopBack x) j (step s m (elapsed x)) := by
  rw [Coiled,step_coil]
  by_cases b : w.opening (w.parts.ofAxis i)
  · obtain ⟨⟨y,_⟩,e⟩ := (v.due a).mp b
    rw [(undone (k:=j) (by rwa [v.edge])).2.2]
    have l := (v.unary u b).lens j v.twin.right
    simp [carry,y,e,winding,Pile.pop,l]
  rw [(intact (k:=j) (by rwa [v.edge])).2.2,v.store]
  exact revise_winding _ _ _ _ _ _ w.pos (by rw [← v.foot];exact w.guide.stage.max _) a

end NR15.Chamber
