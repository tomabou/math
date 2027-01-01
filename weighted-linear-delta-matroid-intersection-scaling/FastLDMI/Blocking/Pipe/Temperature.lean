import FastLDMI.Blocking.Pipe.WatchOut

/-! A static row of the dictionary is stored as a column number. The cold bit is cleared on each assignment. Formerly unused names cannot cause an out-of-range read. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

variable {F₀ F₁ : Finset I}

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

variable {z : Cargo I (Chit I X K)}

variable {cold cool thin : X → Option I} {G₀ G₁ : Finset I}
    {key key' : Option I} {pile : List (Option I)}

def frozen (c : Machine I X) : X → Option I :=
  rowTable c.ord some (fun _ => none)

def warm (cold : X → Option I) (a : X) :=
  Function.update cold a none

def bypassed (cold cool : X → Option I) :=
  ∀ a i, cool a = some i → cold a = some i

def Available (T F : Finset I) (t : Option I) :=
  ∀ i, t = some i → i ∈ F ∩ T

structure Vault (c : Machine I X) (T : Finset I) (A : I → I → K)
    (m : ActiveTape X I K) (cold : X → Option I) : Prop where
  anti : StrictAnti c.ord
  valid : ∀ a i, cold a = some i →
    c.ord i = a ∧ m.book.val a = A i ∧ (a ∈ m.book.used → i ∈ T)
  offered : m.listed ⊆ m.book.used

theorem Vault.initial (o : StrictAnti c.ord) :
    Vault c T A ⟨strip (c.baseTable T A),(T \ c.H).image c.ord,0,μ⟩ (frozen c) := by
  refine ⟨o,?_,image_mono _ sdiff_subset⟩
  intro a i e
  unfold frozen rowTable at e
  dsimp only at e
  split at e
  next p =>
    obtain rfl := Option.some.inj e
    refine ⟨p.choose_spec,?_,?_⟩
    · change rowTable c.ord A (fun _ => 0) a = A p.choose
      exact (congrArg (rowTable c.ord A (fun _ => 0)) p.choose_spec.symm).trans
        (rowTable_get o.injective)
    intro t
    obtain ⟨j,r,d⟩ := mem_image.mp t
    exact o.injective (d.trans p.choose_spec.symm) ▸ r
  contradiction

theorem bypassed.warm : bypassed cold (warm cold a₁) := by
  intro b i w
  by_cases t : b = a₁
  · subst b;simp [Conveyor.warm] at w
  simpa [Conveyor.warm,t] using w

theorem bypassed.chain (h : bypassed cold cool) (d : bypassed cool thin) :
    bypassed cold thin :=
  fun _ _ q => h _ _ (d _ _ q)

theorem Available.keep (h : Available T F₀ (cold a₁)) (b : bypassed cold cool) :
    Available T F₀ (cool a₁) :=
  fun _ q => h _ (b _ _ q)

theorem Available.fresh : Available T F₀ (warm cold a₁ a₁) := by
  simp [Available,warm]

theorem Available.more (h : Available T F₀ key) (v : F₀ ⊆ F₁) :
    Available T F₁ key := fun i q => inter_subset_inter v Subset.rfl (h _ q)

theorem Vault.ordinal (v : Vault c T A m cold) (t : i ∈ F₀ ∩ T) :
    Available T F₀ (cold (c.ord i)) := by
  intro j p
  exact v.anti.injective (v.valid _ _ p).1 ▸ t

theorem Vault.entry (v : Vault c T A m cold) (w : a₁ ∈ m.listed) :
    Available T T (cold a₁) := by
  intro i p
  have t := (v.valid _ _ p).2.2 (v.offered w)
  exact mem_inter.mpr ⟨t,t⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
