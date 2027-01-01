import FastLDMI.Audit.Dual.Annotate

/-! # Erasure keeps the complete optimization output and duration -/

open Finset LDMI
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Entry

variable {X Y Z : Type} {i m : ℕ}

structure Included (f g : Task X Y) : Prop where
  map : ∀ {x y t}, f x y t → g x y t

theorem Included.refl (f : Task X Y) : Included f f := ⟨fun e => e⟩

theorem Included.seq {f g : Task X Y} {h k : Task Y Z} (a : Included f g) (b : Included h k) :
    Included (Task.seq f h) (Task.seq g k) := by
  constructor
  rintro x z t ⟨y,u,v,e,p,rfl⟩
  exact ⟨y,u,v,a.map e,b.map p,rfl⟩

theorem Included.save {f g : Task X Y} (a : Included f g) :
    Included (Task.save f) (Task.save g) := by
  constructor
  rintro x z t ⟨y,u,e,rfl,rfl⟩
  exact ⟨y,u,a.map e,rfl,rfl⟩

theorem Included.loop {f g : Task X X} (a : Included f g) {h : X → Bool}
    (test : Scaling.Code h) :
    Included (Task.Loop test f) (Task.Loop test g) := by
  constructor
  intro x y t e
  induction e with
  | stop x k => exact .stop x k
  | step k p _ ih => exact .step k (a.map p) ih

theorem extend {P Q : Routines X (Answer i Y) i}
    (a : Included P.first Q.first) (b : Included P.next Q.next) :
    Included (Driver.optimize P) (Driver.optimize Q) := by
  have boot : Included (Driver.boot P) (Driver.boot Q) := by
    apply Included.save
    exact Included.seq (Included.refl _) a
  have advance : Included (Driver.advance P) (Driver.advance Q) := by
    apply Included.seq _ (Included.refl _)
    apply Included.seq (Included.refl _)
    apply Included.save
    exact Included.seq (Included.refl _) b
  apply Included.seq _ (Included.refl _)
  apply Included.seq _ (Included.refl _)
  apply Included.seq _ (Included.loop advance _)
  exact Included.seq (Included.refl _) boot

theorem erase {K : Type} [Field K] {E : ChartEngine m i K X}
    {C : StorageOps m i K X} {h : 0 < m} {W : ℕ} {A : Instance i K} :
    Included (Driver.optimize (annotated h E C A W))
      (Driver.optimize ((C.entries h).program E)) :=
  extend ⟨fun e => raw_first e⟩ ⟨fun e => raw_next e⟩

end FastLDMI.Audit.Dual
