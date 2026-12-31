import NR53.Bands
import NR53.WordMask
import NR53.FlagScan

/-! Each stored band address points to a scalar key, an offset, and
a handle for querying individual elements of its represented support. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder.Bands
open Finset UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout
open UMP.Root.UnitStep.Stack
variable {I W F : Type} {n r a b : ℕ} {L st tip : I → ℕ} {m : Menu I n}
  {Z : Finset (Fin r)}

abbrev Tag := Bool × ℕ × ℕ × Mem Bool
abbrev Catalog := Mem (Mem Tag) × Mem (Mem Tag)
abbrev Indexing := ℕ × Output × Catalog

def bands (a : ℕ) := 2*a+1+1
def batchSize (x : Indexing) := x.2.1.1*bands x.1*2

def token (a : ℕ) (q : Catalog) (p : Picks) (j u : ℕ) : Tag :=
  let l := 2*a+1-j
  let k := if j ≤ a then j else l+1
  let v := if u = 0 then (p k).1 else (p k).2
  if j ≤ a then q.1 j v else q.2 l v

def atTag (x : Indexing) (j : ℕ) : Tag :=
  let w := bands x.1
  token x.1 x.2.2 (x.2.1.2 (j/2/w)) (j/2%w) (j%2)
variable {q : Catalog} {code : I → ℕ} {p : Index L m} {out : Output}

structure Refers (code : I → ℕ) (u : Tag) (p : Index L m) : Prop where
  ok : u.1 = true
  key : u.2.1 = code p.1
  rank : u.2.2.1 = offset p
  label : ∀ i : Fin n, u.2.2.2 i.val = true ↔ i ∈ support p

def proper (code : I → ℕ) (u : Tag) (z : Cell L m r) :=
  match z with
  | .inl p => Refers code u p
  | .inr _ => u.1 = false

structure Reads (code : I → ℕ) (x : Indexing) (U : Finset (Index L m)) : Prop where
  valid : ∀ i < batchSize x, (atTag x i).1 = true → ∃ p ∈ U, Refers code (atTag x i) p
  covers : ∀ p ∈ U, ∃ i < batchSize x, Refers code (atTag x i) p

variable [Fintype I] [LinearOrder I]

local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z

structure Tagged (code : I → ℕ) (q : Catalog) (L : I → ℕ) (m : Menu I n)
    (st tip : I → ℕ) (a : ℕ) (Z : Finset (Fin r)) : Prop where
  inj : Function.Injective code
  low : ∀ j < a+1, ∀ i, proper code (q.1 j ((model L m st tip a Z).addr j i)) ((model L m st tip a Z).low j i)
  high : ∀ j < a+1, ∀ i, proper code (q.2 j ((model L m st tip a Z).addr (j+1) i)) ((model L m st tip a Z).high j i)

variable [Field F] [DecidableEq F]
local notation "T" => bandStack F L m st tip a Z
local notation "Y" => Band L m st tip a Z (a+1)

theorem Tagged.fetch (h : Tagged code q L m st tip a Z)
    {e f : Y} {p : (T).T} {ps : Picks}
    (ag : Agree (a+1+1) ps ((D).named F (a+1) e f p))
    (j : Fin (2*a+1+1)) (u : Fin 2) :
    proper code (token a q ps j.val u.val) ((T).grid.points a e f p (u,j)) := by
  have val (k) : (if u.val = 0 then (ps k).1 else (ps k).2) =
      Scheme.seat (ps k) u := by simp only [Scheme.seat,Fin.val_eq_zero_iff]
  by_cases hj : j.val ≤ a
  · obtain ⟨i,k,eq⟩ := (Scheme.touches ag (Nat.lt_succ_of_le hj) u).1
    change proper _ _ ((D).stack F (a+1) |>.grid.points _ _ _ _ _)
    simp only [token,Grid.points,hj,↓reduceIte,val,k,eq]
    exact h.low _ (by omega) i
  · have hj' : j.rev.val < a+1 := by rw [Fin.val_rev];omega
    obtain ⟨i,k,eq⟩ := (Scheme.touches ag hj' u).2
    change proper _ _ ((D).stack F (a+1) |>.grid.points _ _ _ _ _)
    have l : 2*a+1-j.val = j.rev.val := by rw [Fin.val_rev];omega
    simp only [token,Grid.points,hj,↓reduceIte,l,val,k,eq]
    exact h.high _ hj' i

end NR53.Ladder.Bands
