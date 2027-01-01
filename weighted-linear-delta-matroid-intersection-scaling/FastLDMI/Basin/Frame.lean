import FastLDMI.Basin.Grid

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}


variable {z : Fin a → TF.Cell V}

def body (B : Matrix V V K) (Z : Fin a → TF.Cell V) (x : V → K) (j : Fin a) : K :=
  if (Z j).base < j.val then B (Z j).pivot ⬝ᵥ x else 0

def tip (B : Matrix V V K) (f : V → K) (Z : Fin a → TF.Cell V) (x : V → K) :
    Wave.Column (Seat a) K := ⟨f ⬝ᵥ x,lift (body B Z x) 0 0⟩

def base (C : Board (Fin a) K) (w : Wave.Column (Seat a) K) : Board (Seat a) K :=
  (lift C.1 w.head 0,lift (fun j => lift (C.2 j) 0 0) w.row 0)

def close (a : ℕ) (B : Matrix V V K) (A : Site V K) (U : List (TF.Entry V K)) (p : V) :=
  base (setup a B A U).result.1 (tip B A.normal (cells a A.pivot U) (Star.unitVec K p))

def cols (a : ℕ) (B : Matrix V V K) (A : Site V K) (U : List (TF.Entry V K))
    (F : TF.Book V K n) (e : Stop V n) :=
  tip B A.normal (cells a A.pivot U) (Stop.col F e)

omit [DecidableEq K] in
theorem echo (h : Table M z) (g : ∀ i, ∃ X ∈ M, i ∈ X.full) (x f : V → K) (B : Matrix V V K) :
    Atoll.Echo B f (M.map band) x (tip B f z x) := by
  refine ⟨rfl,?_,?_⟩
  · intro Y u j t
    obtain ⟨X,y,rfl⟩ := List.mem_map.mp u
    obtain ⟨i,l,rfl⟩ := (via X _).mp t
    have m : X.cap.val < i.val := h.first _ y _ l
    simp only [tip,at_seat,body,h.atCell X y i (Band.mem l),if_pos m,band]
  intro j t
  rcases split j with ⟨i,rfl⟩|rfl|rfl
  · obtain ⟨X,u,w⟩ := g i
    have m : X.cap.val < i.val := by
      by_contra k
      exact t (by simp [tip,body,h.atCell X u i w,k])
    have e : i ∈ X.via := (mem_insert.mp w).resolve_left
      (show i ≠ X.cap from (show X.cap < i from m).ne')
    exact ⟨_,List.mem_map_of_mem u,(via _ _).mpr ⟨i,e,rfl⟩⟩
  · simp [tip] at t
  simp [tip] at t


end
end FastLDMI.Basin
