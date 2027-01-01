import FastLDMI.TS2.Select.Card

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Select

open Oracle Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] [DecidableEq K] {m n k c l N C : ℕ}
    {w : Fin m → ℕ} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f y : Fin m → K}
    {X : Matrix (Fin n) (Fin m) K} {P : Front.Picks (Fin n) K m}
    {D : Finset (Fin m)} {R : Finset (Fin n)}
    {o : Axis (Fin n)} {a : Axis (Fin m)}
    {i : Fin n} {j : Fin P.length} {u b : Fin m}

variable {L : List (Fin m)} {Y : List (Fin n)} {l₀ : Fin m → Fin n}

def name (l₀ : Fin m → Fin n) : List (Fin m) → List (Fin n) → Pulse (Fin m → Fin n)
  | [],_ => do
    let _ ← ref true
    ref l₀
  | _::_,[] => do
    let _ ← ref false
    let _ ← ref true
    ref l₀
  | x::L,y::Y => do
    let _ ← ref false
    let _ ← ref false
    let _ ← ref L
    let _ ← ref Y
    let i ← ref x
    let j ← ref y
    let u ← name l₀ L Y
    put u i j

theorem name_val (e : L.length = Y.length) (a : L.Nodup) (l₀ : Fin m → Fin n) :
    L.map (name l₀ L Y).val = Y := by
  induction L generalizing Y with
  | nil => simpa using e.symm
  | cons i L ih =>
    cases Y with
    | nil => simp at e
    | cons j Y =>
      have z := ih (Nat.succ.inj e) a.of_cons
      change (i::L).map (Function.update (name l₀ L Y).val i j) = _
      rw [List.map_cons,Function.update_self]
      congr 1
      refine Eq.trans (List.map_congr_left ?_) z
      intro x v
      exact Function.update_of_ne (show x ≠ i from fun h => a.notMem (h ▸ v)) ..

theorem name_time (l₀ : Fin m → Fin n) (L : List (Fin m)) (Y : List (Fin n)) :
    (name l₀ L Y).time ≤ 5+17*L.length := by
  induction L generalizing Y with
  | nil => exact Nat.le_of_ble_eq_true rfl
  | cons i L ih =>
    cases Y with
    | nil => change 5 ≤ _;omega
    | cons j Y =>
      have := ih Y
      rw [name]
      simp only [bind_time,ref_time,Pulse.put,List.length_cons];omega

def names (a : Axis (Fin m)) (i : Fin n) (P : Front.Picks (Fin n) K m)
    (D : Finset (Fin m)) := do
  let L ← Pulse.collect a D
  let q ← tab a fun _ => ref i
  let Y ← Front.labels P
  name q L Y

def Covers (D : Finset (Fin m)) (P : Front.Picks (Fin n) K m) (l₀ : Fin m → Fin n) :=
  D.image l₀ = Front.keys P

theorem map_set (L : List (Fin m)) (p : Fin m → Fin n) :
    L.toFinset.image p = (L.map p).toFinset := by ext; simp

theorem names_ok (a : Axis (Fin m)) (i : Fin n) (e : D.card = P.length) :
    Covers D P (names a i P D).val ∧ (names a i P D).time ≤ 18+m*62 := by
  let L := (Pulse.collect a D).val
  have n : L.Nodup := by unfold L;rw [Pulse.collect_val];exact a.nodup.filter _
  have z : L.toFinset = D := by ext; simp [L,Pulse.collect_val,a.contains]
  have l : L.length = P.length := (List.toFinset_card_of_nodup n).symm.trans
    ((congrArg Finset.card z).trans e)
  have d := l.le.trans (e.ge.trans ((card_le_univ _).trans (Fintype.card_fin _).le))
  have j := Pulse.collect_le a D
  have r := tab_le a (p:=fun _ => ref i) (n:=1) (fun _ => le_rfl)
  have q := Front.labels_time P
  have k := name_time (tab a fun _ => ref i).val L (P.map Prod.fst)
  simp only [names,bind_val,bind_time,Front.labels_val]
  constructor
  · unfold Covers Front.keys
    change D.image (name _ L _).val = _
    conv => lhs;arg 2;rw [←z]
    rw [map_set,name_val (l.trans (List.length_map _).symm) n]
  rw [Axis.length_eq,Fintype.card_fin] at j r
  unfold L at k l d
  omega

end Select

end
end FastLDMI.TS2
