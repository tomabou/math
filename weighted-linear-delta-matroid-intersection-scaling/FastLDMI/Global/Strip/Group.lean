import FastLDMI.Global.Strip.Follow

/-! # Maximal contiguous blocks and their compositional relation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Strip
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}


inductive Chain (v : Axis V) : Entry V W K → Script V W K → Option (Node V K) → Prop
  | final {b r} (e : descent v b.toNode = r) : Chain v b [] r
  | cons {b c S r} (e : descent v b.toNode = some c.toNode) (f : c.follow = true)
      (z : Chain v c S r) : Chain v b (c::S) r

structure Block (v : Axis V) (b : Entry V W K) (S : Script V W K) : Prop where
  first : b.follow = false
  rest : Chain v b S none

inductive Blocks (v : Axis V) : Script V W K → List (Script V W K) → Prop
  | nil : Blocks v [] []
  | cons {b S T l} (x : Block v b S) (y : Blocks v T l) :
      Blocks v ((b::S)++T) ((b::S)::l)

inductive Tail (v : Axis V) : Option (Node V K) → Script V W K → Prop
  | nil : Tail v none []
  | cons {b S} (f : b.follow = true) (r : Chain v b S none) :
      Tail v (some b.toNode) (b::S)

def Joined (v : Axis V) (left : Option (Node V K)) (S T : Script V W K)
    (blocks : List (Script V W K)) :=
  Tail v left T ∧ ∃ Z, Blocks v Z blocks ∧ S = T++Z

def push (b : Entry V W K) (z : Script V W K × List (Script V W K)) :=
  if b.follow then (b::z.1,z.2) else ([],(b::z.1)::z.2)

theorem Tail.first (v₀ : Tail v (descent v b.toNode) S) : Chain v b S none := by
  generalize y : descent v b.toNode = z at v₀
  cases v₀ with
  | nil => exact .final y
  | cons f r => exact .cons y f r

theorem Joined.add {h : Script V W K × List (Script V W K)}
    (p : Joined v (descent v b.toNode) S h.1 h.2) :
    Joined v (source b) (b::S) (push b h).1 (push b h).2 := by
  obtain ⟨t,Z,x,rfl⟩ := p
  cases y : b.follow
  · simp only [source,push,y,Bool.false_eq_true,if_false,Joined,List.nil_append]
    exact ⟨.nil,_,.cons ⟨y,t.first⟩ x,rfl⟩
  simp only [source,push,y,if_true,Joined]
  exact ⟨.cons y t.first,Z,x,rfl⟩

def split (S : Script V W K) := S.foldr push ([],[])

theorem joined (p : Route v left S none) : Joined v left S (split S).1 (split S).2 := by
  generalize e : (none : Option (Node V K)) = right at p
  induction p with
  | nil => subst_vars; exact ⟨.nil,_,.nil,rfl⟩
  | cons _ ih => exact (ih e).add

theorem grouped (p : Route v none S none) : Blocks v S (split S).2 := by
  obtain ⟨t,Z,x,e⟩ := joined p
  have y : (split S).1 = [] := by generalize (split S).1 = a at *;cases t;rfl
  rw [y,List.nil_append] at e
  subst Z
  exact x

end
end FastLDMI.Global.Strip
