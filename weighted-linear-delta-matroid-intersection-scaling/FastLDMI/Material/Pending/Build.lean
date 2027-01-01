import FastLDMI.Material.Pending.Contact
import FastLDMI.Material.Pending.Turn

/-!
# Compiling an opening on an allocated grid

The two counters over the local axes emit a contact block from the
back. After the block, the linear map only reads the recorded rows.
The construction returns the stream in front of a supplied continuation.
-/

namespace FastLDMI.Material.Pending

open Matrix Finset Sum LDMI Polar Polar.Frontier MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {m n k r p H : ℕ}
  {A : Sq K (m+n)} {G : Grid (Fin m) (Fin n) K}
  {i j b : Fin m} {u w : Fin n} {L B : Sq K m} {D J : Flags m}
  {f : Fin p → Fin m} {g : Fin k → Fin m}
  {F : Packet (Fin m) K} {a : Fin m → ℤ}

variable {tail : Program K (m+n)}

def rowRun (f : Fin p → Fin m) (B : Sq K m) (tail : Program K (m+n)) (i : Fin p) :
    List (Fin p) → Result (Program K (m+n))
  | [] => ⟨tail,1+1⟩
  | j::xs =>
    let y := rowRun f B tail i xs
    ⟨.add (cell n B (f i) (f j)) :: y.value,
      1+1+1+y.cost+2+2+1+1+1+1+5+1+1+3+1+2⟩

def blockRun (f : Fin p → Fin m) (B : Sq K m) (tail : Program K (m+n)) :
    List (Fin p) → Result (Program K (m+n))
  | [] => ⟨tail,1+1⟩
  | i::xs =>
    let y := blockRun f B tail xs
    let v := rowRun f B y.value i (List.finRange p)
    ⟨v.value,1+1+1+y.cost+1+1+v.cost⟩

theorem row_run (f : Fin p → Fin m) (B : Sq K m) (tail : Program K (m+n)) (i : Fin p)
    (xs : List (Fin p)) :
    rowRun f B tail i xs =
      ⟨(xs.map fun j => cell n B (f i) (f j)).map Instruction.add ++ tail,2+24*xs.length⟩ := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [rowRun,ih,List.length_cons,List.map_cons,List.cons_append]
    congr 1
    omega

theorem block_run (f : Fin p → Fin m) (B : Sq K m) (tail : Program K (m+n)) :
    blockRun f B tail (List.finRange p) =
      ⟨contacts n f B ++ tail,2+p*(7+24*p)⟩ := by
  have z (xs : List (Fin p)) : blockRun f B tail xs =
      ⟨(xs.flatMap fun i => (List.finRange p).map fun j => cell n B (f i) (f j)).map
        Instruction.add ++ tail,2+xs.length*(7+24*p)⟩ := by
    induction xs with
    | nil => simp [blockRun]
    | cons i xs ih =>
      simp only [blockRun,ih,row_run,List.length_finRange,List.flatMap_cons,List.map_append,
        List.append_assoc,List.length_cons]
      congr 1
      ring
  rw [z,List.length_finRange]; rfl

def opening (F : Packet (Fin m) K) (f : Fin p → Fin m) (g : Fin k → Fin m)
    (w u : Fin n) : Program K (m+n) :=
  swap K F.hub w ++ (contacts n f F.skew ++ ([linear n g F.linear] ++ swap K F.initial u))

def openingRun (F : Packet (Fin m) K) (f : Fin p → Fin m) (g : Fin k → Fin m)
    (w u : Fin n) (tail : Program K (m+n)) : Result (Program K (m+n)) :=
  let e := swapRun F.initial u tail
  let t := linearRun n g F.linear
  let r := blockRun f F.skew (t.value::e.value) (List.finRange p)
  let v := swapRun F.hub w r.value
  ⟨v.value,1+1+e.cost+1+1+t.cost+1+2+1+r.cost+1+1+v.cost⟩

theorem opening_run (F : Packet (Fin m) K) (f : Fin p → Fin m) (g : Fin k → Fin m)
    (w u : Fin n) (tail : Program K (m+n)) :
    (openingRun F f g w u tail).value = opening F f g w u ++ tail ∧
    (openingRun F f g w u tail).cost ≤ 512*((m+n+1)*(k+1)+p^2) := by
  obtain ⟨e₁,e₂⟩ := swap_run F.initial u tail
  obtain ⟨t₁,t₂⟩ := linear_run n g F.linear
  simp only [openingRun,e₁,t₁,block_run]
  obtain ⟨v₁,v₂⟩ := swap_run F.hub w
    (contacts n f F.skew ++ linear n g F.linear::(swap K F.initial u ++ tail))
  rw [v₁]
  constructor
  · simp [opening]
  · have : p ≤ p^2 := Nat.le_self_pow (by omega) _
    nlinarith

theorem opening_exact (v : F.Valid a) (c : Chosen J f) (t : Local J F.skew)
    (s : Chosen D g) (x : Sparse (mask D) F.linear) (w u : Fin n)
    (A : Sq K (m+n)) :
    decode (applyList A (opening F f g w u)) = F.opened (decode A) w u := by
  rw [opening,apply_append,apply_append,apply_append,swap_exact,
    show ∀ (M : Sq K (m+n)), applyList M [linear n g F.linear] =
      Instruction.apply M (linear n g F.linear) from fun _ => rfl,linear_exact x s,
    contact_exact c t v.alt,swap_exact]
  rfl

end
end FastLDMI.Material.Pending
