import Tests.RestartPivots

/-!
# Cofactors at the three realized shell terminals

The proposed arms are input. The test checks successive contacts in
the table after both insertions, the intervening mate edges and the
absence of repeats. Removing the bud p gives the odd index set for
the cofactors. We expand the Pfaffian over the binary field and keep
only nonretired positions at the target height.
-/

namespace GMP.RestartTerminals

open RestartPivots RestartPivots.Slot

abbrev Arm := List Duo

def shortArm : Arm := [(p,q),(xi,tau),(A0,A1)]
def closing : Arm := [(p,q),(xi,tau),(B0,B1),(C1,C0),(E1,E0),(D1,D0)]
def longest : Arm := [(p,q),(F0,F1),(D0,D1),(E0,E1),(C0,C1),(B1,B0),(tau,xi)]

def pairs : Arm :=
  [(p,q),(xi,tau),(A0,A1),(B0,B1),(C0,C1),(D0,D1),(E0,E1),(F0,F1)]

def follow (x : Slot) : Arm → Bool
  | [] => true
  | (a,b) :: rest => date5 x a && (pairs.contains (a,b) || pairs.contains (b,a)) &&
      follow b rest

def slots (arm : Arm) := arm.flatMap fun e => [e.1,e.2]

def valid (arm : Arm) (z : Slot) : Bool :=
  let visit := s0 :: slots arm
  visit.eraseDups.length == visit.length && visit.getLast? == some z && follow s0 arm

theorem arms :
    valid shortArm A1 = true ∧ valid closing D0 = true ∧ valid longest xi = true := by
  decide

/-- In characteristic two all signs in the first-row expansion are positive.
Each summand deletes two matched indices from a list without repetitions. -/
def row (k : Table) (next : List Slot → Bool) (x : Slot) (xs : List Slot) : Bool :=
  xs.foldl (fun acc y =>
    if k x y then Bool.xor acc (next (xs.filter (· != y))) else acc) false

private theorem agree (k : Table) (x : Slot) (xs : List Slot) {a b : List Slot → Bool}
    (h : ∀ ys, ys.length ≤ xs.length → a ys = b ys) :
    row k a x xs = row k b x xs := by
  unfold row
  apply congrArg (fun body : Bool → Slot → Bool => xs.foldl body false)
  funext acc y
  rw [h _ (List.length_filter_le ..)]

private def expand (k : Table) : Nat → List Slot → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n+1, x :: xs => row k (expand k n) x xs

private theorem stable (k : Table) (n m : Nat) (u : List Slot)
    (hn : u.length ≤ n) (hm : u.length ≤ m) :
    expand k n u = expand k m u := by
  induction n generalizing m u with
  | zero =>
    cases u with
    | nil => cases m <;> rfl
    | cons => simp at hn
  | succ n ih =>
    cases u with
    | nil => cases m <;> rfl
    | cons x xs =>
      cases m with
      | zero => simp at hm
      | succ m =>
        change row k (expand k n) x xs = row k (expand k m) x xs
        apply agree
        intro ys h
        exact ih m ys (Nat.le_trans h (Nat.le_of_succ_le_succ hn))
          (Nat.le_trans h (Nat.le_of_succ_le_succ hm))

/-- The length of the list suffices as a recursion bound. -/
def pf (k : Table) (xs : List Slot) := expand k xs.length xs

theorem pf_empty (k : Table) : pf k [] = true := rfl

theorem pf_cons (k : Table) (x : Slot) (xs : List Slot) :
    pf k (x :: xs) = row k (pf k) x xs :=
  agree k x xs (a := expand k xs.length) (b := pf k)
    (fun ys h => stable k xs.length ys.length ys h (Nat.le_refl _))

/-- Support of the vector of principal deletion Pfaffians. -/
def support (arm : Arm) : List Slot :=
  let u := (slots arm).filter (· != p)
  u.filter fun x => pf date5 (u.filter (· != x))

theorem low : support shortArm = [A1] := by decide

theorem fourth : support closing = [D0] := by decide

theorem fifth : support longest = [F0,B0,xi] := by decide

/-- The original records touched by each arm, identified by their
first slots. Auxiliary records contribute no original pairs. -/
def changed (a : Arm) : List Slot :=
  (pairs.filter (fun e => e.1 != p && e.1 != xi && (slots a).contains e.1)).map Prod.fst

theorem decoded :
    changed shortArm = [A0] ∧ changed closing = [B0,C0,D0,E0] ∧
    changed longest = [B0,C0,D0,E0,F0] := by decide

/-- Representative update on an insertion. The retiring head passes
its support to the bud and adds it to the other head over F₂. -/
def update (r : Slot → List Slot) (head other bud tip : Slot) (x : Slot) : List Slot :=
  if x == bud then r head else
  if x == head || x == tip then [] else
  if x == other then
    (r other).filter (fun u => !(r head).contains u) ++
    (r head).filter (fun u => !(r other).contains u)
  else r x

def rep := update (update (fun u => [u]) A0 B0 xi tau) F0 xi p q

def visible (a : Arm) : List Slot :=
  (support a).filter fun x => level x == (changed a).length && !(rep x).isEmpty

theorem terminals :
    visible shortArm = [A1] ∧ visible closing = [D0] ∧ visible longest = [xi] := by
  simp only [visible,low,fourth,fifth]
  decide

/-- At height five F0 is retired. The surviving representative must
keep A0 to read the contact with G1. -/
theorem fifth_read :
    (support longest).filter (fun x => level x == 5) = [F0,xi] ∧
    rep F0 = [] ∧ rep xi = [A0,F0] ∧
    fundamental path G1 F0 = false ∧ fundamental path G1 A0 = true ∧
    date5 G1 xi = true := by
  rw [fifth]
  decide

end GMP.RestartTerminals
