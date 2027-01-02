import NR15.Root.MergeCodes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable {B₁ B₂ B₃ : Finset I} {P₀ : Net.Plan} {D₁ : Stages I F}
    {j₀ : I} {Y₀ : Sequence I F}
open Matrix Module

open NR15.DP
variable {A₁ : Columns F} {P₂ : Finset ℕ} {D₂ : ℕ → I → F}

variable {W₀ : Stages I F} {h₀ : Finset ℕ}
    {X₀ : List (Net.Token I F)} {Z₂ : Net.Deck I F}
    {u₂ : ℕ → ℕ}


variable {ids : DNS.Stack} {W₁ : DNS.Book} {E₁ : Mem DNS.Stack}

abbrev Leads (F : Type) := Wires.Code F × Wires.Code F

def chooseCode (s : Leads F) (u : Bool) := if u then s.2 else s.1

def precede (s : Leads F) (q : Wires.Result F) : Wires.Result F :=
  (((joined s.1 q.1.1.1,q.1.1.2),joined s.2 q.1.2),q.2)

def enclose (s : Leads F) (q : Wires.Flagged F) : Wires.Flagged F :=
  (precede s q.1,((joined s.1 q.2.1.1.1,joined s.2 q.2.1.1.2),q.2.1.2),q.2.2)

structure Reading (s : Leads F) (a b : ℕ) (P : Cable) (Y : Finset ℕ)
    (v : ℕ → I → F) (e : I → ℕ) (χ : I → Bool) : Prop where
  range : a ≤ b
  guard : ∀ u, Guard a b (chooseCode s u)
  load : ∀ u g m, (∀ j, Lit u (χ j) → m (e j) = g j) →
    supply Y P g v u (evaluate (chooseCode s u) m)

variable {pre : Leads F}

variable (c₀ : Fabric X D x y v L B line (tonesAt χ price))
include c₀
theorem Fabric.preceded (e : Reading pre a (base B) (input B) (x.named ∪ D) v e₀ χ)
    (η : ℕ → Finset I) :
    Wires.Correct e₀ χ price a (Sheet.sequence x y v η L) (precede pre (publish B)) := by
  have s : Wires.len (publish B) = (Sheet.sequence x y v η L).length := by
    simpa [Sheet.sequence,publish,Wires.len] using c₀.size
  have h (j : ℕ) (l : j < L.length) : j < Loom.size B := c₀.size ▸ l
  refine ⟨s,?_,?_,Loom.published _,?_,?_,(e.guard false).join (c₀.guard false all) e.range (publish_le B),
    (e.guard true).join (c₀.guard true all) e.range (publish_le B),e.range.trans (publish_le B)⟩
  · intro i t j m
    simp only [Sheet.sequence,List.getElem_map] at m
    have a : i < L.length := by simpa [Sheet.sequence] using t
    have u := c₀.colors a j m
    rw [← listed_publish B (h i a)] at u
    exact congrArg Prod.fst u
  · intro i t j m
    simp only [Sheet.sequence,List.getElem_map] at m
    have a : i < L.length := by simpa [Sheet.sequence] using t
    have u := c₀.colors a j m
    rw [← listed_publish B (h i a)] at u
    exact congrArg Prod.snd u
  · intro m g d i t _
    have a : i < L.length := by simpa [Sheet.sequence] using t
    have u := c₀.hold (e.load false g m (fun j _ => d j trivial)) a (lit_true _) (keep:=all) rfl
    rw [← listed_publish B (h i a)] at u
    change evaluate (joined pre.1 (code B false all)) m ((Wires.complete (publish B)).2 i) = _
    rw [eval_joined]
    simpa only [Sheet.sequence,List.getElem_map] using! u
  intro m g d i t r
  have a : i < L.length := by simpa [Sheet.sequence] using t
  have l : Lit true (cell B i).2.1 := by
    rw [← listed_publish B (h i a)]; exact fun _ => r
  have z := c₀.hold (e.load true g m (fun j q => d j (q rfl))) a l (keep:=all) rfl
  rw [← listed_publish B (h i a)] at z
  change evaluate (joined pre.2 (code B true all)) m ((Wires.complete (publish B)).2 i) = _
  rw [eval_joined]
  simpa only [Sheet.sequence,List.getElem_map] using! z


end NR15.Root.Loom
