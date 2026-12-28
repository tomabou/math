import GMP.Room.Moves
import GMP.Panels.Schedule.Run

/-!
# Carrying an immutable directory through the short-range protocol

Every command operates on the second component of the workspace.
This file proves that the entire inspection and repair procedure
preserves the first component with the same scalar-operation charge.
-/

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Room GMP.Panels.Dispatch GMP.Panels.Short

variable {S T : Type} (D : Dispatch.Service S) (H : Short.Tools S) (x : T) (s : S)
  (j : Dispatch.Keys)

def tools (T : Type) (H : Short.Tools S) : Short.Tools (T × S) :=
  ⟨ask T H.cross,send T H.repair,ask T H.kind⟩

variable {A U V : Type}

def attach (x : T) (z : Run (S × V)) : Run ((T × S) × V) :=
  (((x,z.1.1),z.1.2),z.2)

theorem cover {c' : Run A} {c : Run U} {k' : A → Run ((T × S) × V)}
    {k : U → Run (S × V)} (fee : c'.2 = c.2) (eqn : k' c'.1 = attach x (k c.1)) :
    Cost.bind c' k' = attach x (Cost.bind c k) := by
  simp only [Cost.bind,eqn,fee,attach]

theorem fork {test : Run Bool} {f' g' : Unit → Run ((T × S) × V)}
    {f g : Unit → Run (S × V)}
    (l : f' () = attach x (f ())) (r : g' () = attach x (g ())) :
    branch test f' g' = attach x (branch test f g) := by
  simp only [branch,l,r]
  by_cases h : test.1 = true <;> simp [h,attach]

theorem limitedProbe :
    privateCompare (ask T D.directory.seek) ((x,s),j) =
      attach x (privateCompare D.directory.seek (s,j)) := by
  unfold privateCompare
  refine cover _ rfl ?_
  unfold privateNext
  refine fork _ ?_ rfl
  refine cover _ rfl ?_
  unfold privatePair
  exact fork _ rfl rfl

end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Room GMP.Panels.Dispatch GMP.Panels.Short

variable {S T : Type} (D : Dispatch.Service S) (H : Short.Tools S) (x : T) (s : S)
  (j : Dispatch.Keys)

def frameProbe (x : T) (z : Run (Response S)) : Run (Response (T × S)) :=
  ((z.1.1,(x,z.1.2.1),z.1.2.2),z.2)

theorem commonProbe (a b : Bool) :
    Dispatch.select (service T D) (j,(x,s),a,b) =
      frameProbe x (Dispatch.select D (j,s,a,b)) := by
  cases a <;> cases b <;>
    simp only [Dispatch.select,branch,Cost.ret,Bool.false_eq_true,ite_false,ite_true,
      restricted,frame,service,directory,limitedProbe] <;> rfl

theorem compareProbe :
    Dispatch.probe (service T D) ((x,s),j) =
      frameProbe x (Dispatch.probe D (s,j)) := by
  have q : ∀ j' : Keys, ((service T D).classify.run ((x,s),j')) =
      attach x (D.classify.run (s,j')) := fun _ => rfl
  simp only [Dispatch.probe,Cost.bind,frame,q,attach]
  rw [show (D.classify.run (s,j)).1.2 =
    ((D.classify.run (s,j)).1.2.1,(D.classify.run (s,j)).1.2.2) from rfl,commonProbe]
  rfl

theorem inspectEven :
    Short.even (service T D) ((x,s),j) = attach x (Short.even D (s,j)) := by
  unfold Short.even
  refine fork _ rfl ?_
  simp only [frame,compareProbe]
  refine cover _ rfl ?_
  unfold orient
  exact fork _ rfl rfl
end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Room GMP.Panels.Dispatch GMP.Panels.Short

variable {S T : Type} (D : Dispatch.Service S) (H : Short.Tools S) (x : T) (s : S)
  (j : Dispatch.Keys)

theorem inspectPrivate (q : Directory S) (b : Bool) :
    Short.privateFirst (directory T q) (tools T H) ((x,s),j,b) =
      attach x (Short.privateFirst q H (s,j,b)) := by
  unfold Short.privateFirst
  refine cover _ rfl ?_
  refine fork _ ?_ rfl
  exact fork _ rfl rfl

theorem inspectInverse (q : Directory S) (b : Bool) :
    Short.inverse (directory T q) (tools T H) ((x,s),j,b) =
      attach x (Short.inverse q H (s,j,b)) := by
  simp only [Short.inverse,inspectPrivate]
  exact cover _ rfl rfl

theorem inspectRoute (q : Directory S) (a b : ℕ) :
    Short.route (directory T q) (tools T H) (j,(x,s),a,b) =
      attach x (Short.route q H (j,s,a,b)) := by
  unfold Short.route
  refine fork _ (fork _ rfl rfl) ?_
  refine fork _ (fork _ rfl ?_) (fork _ ?_ rfl)
  · exact cover _ rfl (inspectInverse _ _ _ _ _ _)
  · exact cover _ rfl (inspectPrivate _ _ _ _ _ _)

theorem inspectOdd (q : Directory S) :
    Short.odd (directory T q) (tools T H) ((x,s),j) =
      attach x (Short.odd q H (s,j)) := by
  unfold Short.odd
  exact cover _ rfl (inspectRoute _ _ _ _ _ _ _)

theorem inspectBoth :
    (Short.inspector (service T D) (tools T H)).run ((x,s),j) =
      attach x ((Short.inspector D H).run (s,j)) := by
  simp only [Short.inspector,Short.inspection]
  exact cover _ rfl (fork _ (inspectEven _ _ _ _) (inspectOdd _ _ _ _ _))
end GMP.Panels.Shelf

namespace GMP.Panels.Shelf

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Driver UMP.HI
open GMP.Reduction.ArrayCode GMP.Outer

variable {n m k c d : ℕ} {K C : ℝ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}

open GMP.Room GMP.Panels.Dispatch GMP.Panels.Short

variable {S T : Type} {D : Dispatch.Service S} {H : Short.Tools S}
  {B : Board (Fin n)} {L : Guide B} {C : Colors.Catalog D.directory n}

def protocol (P : T → Prop) (Q : Protocol L C H (inspector D H)) :
    Protocol L (Room.book P C) (tools T H) (inspector (service T D) (tools T H)) where
  levels := Q.levels
  spare s := Q.spare s.2
  unresolved s := Q.unresolved s.2
  unit := Q.unit
  initial := fun u s ok => Q.initial u s.2 ok.2
  discard := fun u s ok i kept => Q.discard u s.2 ok.2 i kept
  unite := fun u s ok i j req eq => Q.unite u s.2 ok.2 i j req eq
  inspect := by
    rintro u ⟨x,s⟩ ok acc i j live pos
    rw [inspectBoth]
    obtain ⟨fresh,docs⟩ := Q.inspect u s ok.2 acc i j live pos
    exact ⟨⟨ok.1,fresh⟩,docs⟩
  repair := by
    intro u s ok i unknown why
    obtain ⟨fresh,docs⟩ := Q.repair u s.2 ok.2 i unknown why
    exact ⟨⟨ok.1,fresh⟩,docs⟩

/-- Supported short-range protocol or ordinary comparison.
The choice is fixed across all dates of a procedure. -/
def Offers (D : Dispatch.Service S) (B : Board (Fin n)) (C : Colors.Catalog D.directory n)
    (k : ℕ) : Option (Short.Tools S) → Prop
  | .none => Supports D B C
  | .some H => ∃ L : Guide B, ∃ Q : Protocol L C H (inspector D H),
      (Q.unit+13)*(k+2) ≤ C.price

theorem offers_lift {τ : Option (Short.Tools S)} (P : T → Prop) (o : Offers D B C k τ) :
    Offers (service T D) B (Room.book P C) k (τ.map (tools T)) := by
  cases τ with
  | none => exact Room.supports P o
  | some H =>
    obtain ⟨L,Q,ok⟩ := o
    exact ⟨L,protocol P Q,ok⟩
end GMP.Panels.Shelf
