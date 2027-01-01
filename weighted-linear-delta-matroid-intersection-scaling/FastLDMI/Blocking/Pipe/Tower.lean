import FastLDMI.Blocking.Pipe.BurstPrefix

/-! Heterogeneous stack. An ideal trace of the whole stack stops on one and the same signal. The interpreter suspends the producer at each local checkpoint and drains the entire lower stack before continuing. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

inductive Tower (I : Type) : Type → Type → Type 1 where
  | endpt : Tower I Unit Unit
  | layer {A O S Y : Type} : Driver I A O S → Tower I O Y → Tower I A (S × Y)

def Tower.depth {I A S : Type} : Tower I A S → ℕ
  | .endpt => 0
  | .layer _ d => d.depth + 1

abbrev Pure (I A S : Type) := S → List A → Bool → Bill I → Prop
abbrev Engine (I A S : Type) := S → List A → Finset I → S → Bool → Bill I → ℕ → Prop

inductive EndTrace : Pure I Unit Unit where
  | cold : EndTrace () [] false .empty
  | hot : EndTrace () [()] true .empty

inductive EndDrive : Engine I Unit Unit where
  | empty {C} : EndDrive () [] C () false .empty 0
  | report {C xs} : EndDrive () (()::xs) C () true .empty 0

inductive Link (p : Driver I A O S) (d : Pure I O Y) : Pure I A (S × Y) where
  | through {s t xs ys win a b} :
      Row p s xs ys win a → d t ys win b →
      Link p d (s,t) xs win (a.join b)

inductive Push (L cap : ℕ) (p : Driver I A O S) (d : Engine I O Y) : Engine I A (S × Y) where
  | win {s u xs C t vs zs hard a v b m} :
      Burst p L cap C s xs t vs zs hard a →
      d u zs (a.stock C) v true b m →
      Push L cap p d (s,u) xs C (t,v) true (a.join b) (m+1)
  | idle {s u xs C t vs zs a v b m} :
      Burst p L cap C s xs t vs zs false a →
      d u zs (a.stock C) v false b m →
      Push L cap p d (s,u) xs C (t,v) false (a.join b) (m+1)
  | again {s u xs C t vs zs a v b m final w c n} :
      Burst p L cap C s xs t vs zs true a →
      d u zs (a.stock C) v false b m →
      Push L cap p d (t,v) vs ((a.join b).stock C) final w c n →
      Push L cap p d (s,u) xs C final w ((a.join b).join c) (m+1+n)

def Exact : {A S : Type} → Tower I A S → Pure I A S
  | _,_,.endpt => EndTrace
  | _,_,.layer p d => Link p (Exact d)

def Drive (L cap : ℕ) : {A S : Type} → Tower I A S → Engine I A S
  | _,_,.endpt => EndDrive
  | _,_,.layer p d => Push L cap p (Drive L cap d)

end FastLDMI.Blocking.Route.Pipe.Spool
