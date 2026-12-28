import GMP.Near.Union.Loop

/-!
# Checked cache allocation and search
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

def install (v : Graph × ℕ) : Run Cache :=
  Cost.bind (size v.1.1) fun cells =>
  Cost.bind (Cost.sub cells 1) fun nodes =>
  Cost.bind (Cost.add nodes 1) fun stride =>
  Cost.bind (Cost.mul v.2 stride) fun n => alloc n 0

theorem checkedInstall : Checked Bit (fun v => keep v (install v)) := by
  unfold install
  apply letKeep (.size (.fst (.fst .arg)))
  apply letKeep (.idx .sub (.snd .arg) (.lit .index 1))
  apply letKeep (.idx .add (.snd .arg) (.lit .index 1))
  apply letKeep (.idx .mul (.snd (.fst (.fst (.fst .arg)))) (.snd .arg))
  have mv : Move Bit (fun v : ((((Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => (v.1.1.1.1,v.2)) := by certify_cost
  exact .input mv
    (.frame (.alloc .index .arg (.lit .index 0)))

variable {E : Type}

abbrev Job (E : Type) := Context × Local E
abbrev Ready (E : Type) := (ℕ × Context) × Machine E

def start (v : Job E) : Run (Ready E) :=
  Cost.bind (size v.2.2) fun cells =>
  Cost.bind (Cost.mul 10 cells) fun steps =>
  Cost.bind (Cost.add steps 4) fun n =>
  Cost.bind (newArray (Y := Record) ()) fun t =>
  Cost.bind (appendCell (t,(0,visit v.1.2.2.1))) fun d =>
  ret ((n,v.1),(v.2,d),1,0)

def walk (b : Backend E) (v : Ready E) :=
  repeatUntil v.1.1 (fun _ => step b v.1.2.1 v.1.2.2) v.2

def readout (s : Machine E) := (s.1.1,s.2.2)

def search (b : Backend E) (v : Job E) : Run (Local E × ℕ) :=
  Cost.bind (start v) fun x =>
  let z := walk b x
  (readout z.1,z.2)

theorem checkedStart : Checked Bit (start (E := E)) := by
  have su : Scalar Bit Unit := .unit
  have cell := record Bit
  have x : Move Bit (fun v : ((Job E × ℕ) × ℕ) × ℕ =>
      ((v.1.1.1,v.2),())) := by certify_cost
  have y : Move Bit (fun v : (Job E × ℕ) × Buffer =>
      (((v.1.2,v.1.1.1),v.1.1.2),v.2,(0 : ℕ),visit v.1.1.1.2.2.1)) := by
    unfold visit
    certify_cost
  have z : Move Bit (fun v : ((ℕ × Context) × Local E) × Buffer =>
      (v.1.1,(v.1.2,v.2),(1 : ℕ),(0 : ℕ))) := by certify_cost
  have beginStack := Checked.input x (.frame (.newArray (.scalar cell)))
  have insertTop := Checked.input y (.frame (.appendCell (.scalar cell)))
  exact .bind (.size (.snd (.snd .arg)))
    (.bind (.idx .mul (.lit .index 10) (.snd .arg))
      (.bind (.idx .add (.snd .arg) (.lit .index 4))
        (.pipe beginStack (.pipe insertTop (.value z)))))

theorem checkedWalk (b : Backend E) :
    Checked Bit (fun v : Ready E => keep v.1 (walk b v)) := by
  have before : Move Bit (fun z : ℕ × Ready E =>
      (z.2.1.1,z.2.1.2,z.2.2)) := by certify_cost
  have after : Move Bit (fun v : ℕ × Context × Output E =>
      (((v.1,v.2.1),v.2.2.1),v.2.2.2)) := by certify_cost
  exact Greedy.checkedUntil (bound := fun v : ℕ × Context => v.1)
    (body := fun _ z => step b z.2.1 z.2.2) (.fst .arg)
    (.output (.input before (.frame (checkedTick b))) after)

theorem checkedSearch (b : Backend E) :
    Checked Bit (fun v : Job E => keep v.1 (search b v)) := by
  have mv : Move Bit (fun v : Ready E => (v.1.2,readout v.2)) := by
    unfold readout
    certify_cost
  exact .pipe checkedStart (.output (checkedWalk b) mv)

end GMP.Near.Union
