import FastLDMI.Peel.Slice

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Peel
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing Scant
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}

abbrev Item (V K : Type) := ℕ × Event V K

def tag (o : Event V K) : Item V K := (o.scope.card,o)

def items (s : Fin k → Event V K) (J : Finset (Fin k)) := (tape s J).map tag

@[simp] theorem items_length : (items s J).length = J.card := by simp [items]

theorem items_cons (e : ∀ a ∈ J, a < u) :
    items s (insert u J) = tag (s u) :: items s J := by
  rw [items,tape_cons e,List.map_cons]; rfl

def pick (a j : Item V K) (z : List (Event V K) × List (Item V K)) := do
  let n ← fst a
  let h ← snd a
  let C ← ref h.scope
  let m ← fst j
  let x ← snd j
  let i ← ref x.hub
  let y ← bit C i
  let u ← plus m m
  let e ← Pulse.lt n u
  let t ← test y (fun _ => ref e) (fun _ => ref false)
  let p ← fst z
  let q ← snd z
  test t (fun _ => do
    let r ← Pulse.cons x p
    Pulse.join r q) (fun _ => do
    let r ← Pulse.cons j q
    Pulse.join p r)

theorem pick_val (o x : Event V K) (z : List (Event V K) × List (Item V K)) :
    (pick (tag o) (tag x) z).val =
      if big o x then (x::z.1,z.2) else (z.1, tag x::z.2) := by
  simp only [pick,bind_val,ref_val,Pulse.fst,Pulse.snd,test_val,tag,bit,plus,Pulse.lt,
    Pulse.cons,Pulse.join,big,two_mul,decide_eq_true_eq]
  split <;> simp_all

theorem pick_time (a j : Item V K) (z : List (Event V K) × List (Item V K)) :
    (pick a j z).time ≤ 50 := by
  simp only [pick,bind_time,ref_time,Pulse.fst,Pulse.snd,test_time,bit,plus,Pulse.lt,
    Pulse.cons,Pulse.join]
  split_ifs <;> decide

def sift (a : Item V K) (xs : List (Item V K)) :=
  roll xs ref ([],[]) (pick a)

theorem sift_le (a : Item V K) (xs : List (Item V K)) :
    (sift a xs).time ≤ 3 + xs.length*57 :=
  roll_le xs _ _ (p:=ref) (n:=1) (fun _ => le_rfl) (pick_time a)

theorem sift_cons (a x : Item V K) (xs : List (Item V K)) :
    (sift a (x::xs)).val = (pick a x (sift a xs).val).val := rfl

theorem sift_val (s : Fin k → Event V K) (J : Finset (Fin k)) (u : Fin k) :
    (sift (tag (s u)) (items s J)).val =
      (tape s (part s J u),items s (J \ part s J u)) := by
  induction J using Finset.induction_on_max with
  | h0 => simp [sift,items,part,tape,roll]
  | step a J h ih =>
    rw [items_cons h]
    rw [sift_cons,pick_val,ih]
    by_cases e : big (s u) (s a)
    · have p : part s (insert a J) u = insert a (part s J u) := by simp [part,filter_insert,e]
      have q : insert a J \ part s (insert a J) u = J \ part s J u := by
        ext x; simp [e];grind
      rw [if_pos e,q,p,tape_cons (fun _ t => h _ (mem_part.mp t).1)]
    have p : part s (insert a J) u = part s J u := by simp [part,filter_insert,e]
    have q : insert a J \ part s (insert a J) u = insert a (J \ part s J u) := by
      ext x; simp [e];grind
    rw [if_neg e,q,p,items_cons (fun _ t => h _ (mem_sdiff.mp t).1)]

end
end FastLDMI.Peel
