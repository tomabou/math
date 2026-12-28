import GMP.Execution.Physical

/-!
# Executable witnesses for the scalar-array reduction

A witness contains ordinary scalar code as data. The second field
connects that code to an existing function on values and costs.
Thus the resulting code can be inspected or run without extracting
a witness from an existential proposition.
-/

namespace GMP.Flat

open GMP.Execution GMP.Execution.ScalarTrace

variable {F W X Y Z : Type}

structure Borrow (F : Type) {X Y : Type} (p : X → Y) where
  view : ReadView F X Y
  correct : ∀ x, view.run x = p x

namespace Borrow

def arg : Borrow F (fun x : X => x) := ⟨.arg,fun _ => rfl⟩

def lit (s : Format F false Y) (y : Y) : Borrow F (fun _ : X => y) :=
  ⟨.lit s y,fun _ => rfl⟩

def fst {p : X → Y × Z} (a : Borrow F p) : Borrow F (fun x => (p x).1) :=
  ⟨.fst a.view,fun x => congrArg Prod.fst (a.correct x)⟩

def snd {p : X → Y × Z} (a : Borrow F p) : Borrow F (fun x => (p x).2) :=
  ⟨.snd a.view,fun x => congrArg Prod.snd (a.correct x)⟩

def pair {p : X → Y} {q : X → Z} (a : Borrow F p) (b : Borrow F q) :
    Borrow F (fun x => (p x,q x)) :=
  ⟨.pair a.view b.view,fun x => Prod.ext (a.correct x) (b.correct x)⟩

def comp {p : X → Y} {q : Y → Z} (a : Borrow F p) (b : Borrow F q) :
    Borrow F (fun x => q (p x)) :=
  ⟨.comp a.view b.view,fun x => (b.correct _).trans (congrArg q (a.correct x))⟩

end Borrow

structure Wire (F : Type) {X Y : Type} (p : X → Y) where
  move : Transfer F X Y
  correct : ∀ x, move.run x = p x

namespace Wire

def arg : Wire F (fun x : X => x) := ⟨.arg,fun _ => rfl⟩

def save {p : X → Y} (s : Format F false Y) (v : Borrow F p) :
    Wire F (fun x => (x,p x)) :=
  ⟨.save s v.view,fun x => Prod.ext rfl (v.correct x)⟩

def take {p : X → Y} (s : Format F false Y) (v : Borrow F p) : Wire F p :=
  ⟨.take s v.view,v.correct⟩

def fst : Wire F (fun x : X × Y => x.1) := ⟨.fst,fun _ => rfl⟩
def snd : Wire F (fun x : X × Y => x.2) := ⟨.snd,fun _ => rfl⟩
def swap : Wire F (fun x : X × Y => (x.2,x.1)) := ⟨.swap,fun _ => rfl⟩

def assoc : Wire F (fun x : (X × Y) × Z => (x.1.1,x.1.2,x.2)) :=
  ⟨.assoc,fun _ => rfl⟩

def unassoc : Wire F (fun x : X × Y × Z => ((x.1,x.2.1),x.2.2)) :=
  ⟨.unassoc,fun _ => rfl⟩

def split {p : X → Y} {q : Z → W} (a : Wire F p) (b : Wire F q) :
    Wire F (fun x : X × Z => (p x.1,q x.2)) :=
  ⟨.split a.move b.move,fun x => Prod.ext (a.correct x.1) (b.correct x.2)⟩

def comp {p : X → Y} {q : Y → Z} (a : Wire F p) (b : Wire F q) :
    Wire F (fun x => q (p x)) :=
  ⟨.comp a.move b.move,fun x => (b.correct _).trans (congrArg q (a.correct x))⟩

end Wire

end GMP.Flat
