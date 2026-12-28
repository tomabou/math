import GMP.Panels.ScanExit

/-!
# First-pass search in a list with monotone permissions
-/

namespace GMP.Panels.Commit

open GMP.Cost

variable {S R : Type} {n : ℕ} {E : Entry S} {F : Funds S} {N : Names n R} {B : Board R}
  {w : Face (Index n)} {b : Drawer} {xs : List (Fin n)}
  {base shift i : ℕ} {x : Fin n} {s : S} {T : Fin n → R → Bit}

def permitted (b : Drawer) (xs : List (Fin n)) :=
  xs.filter fun x => allowed b x.val

def wins (N : Names n R) (B : Board R) (w : Face (Index n))
    (T : Fin n → R → Bit) (x : Fin n) : Prop :=
  Face.trial B.A (Face.recode N.atFlag w) (T x) ≠ 0

def Listed (b : Drawer) (base shift i : ℕ) (xs : List (Fin n)) : Prop :=
  ∀ k a, xs[k]? = some a → item b (base+(i+k)) + shift = a.val

theorem Listed.head (h : Listed b base shift i (x::xs)) :
    item b (base+i) + shift = x.val := h 0 x rfl

theorem Listed.tail (h : Listed b base shift i (x::xs)) :
    Listed b base shift (i+1) xs := by
  intro k a e
  rw [show i+1+k = i+(k+1) by omega]
  exact h (k+1) _ e

theorem permitted_yes (yes : allowed b x.val = true) :
    permitted b (x::xs) = x :: permitted b xs := by simp [permitted,yes]

theorem permitted_no (no : allowed b x.val = false) :
    permitted b (x::xs) = permitted b xs := by simp [permitted,no]

def SupportedList (E : Entry S) (F : Funds S) (N : Names n R)
    (B : Board R) (w : Face (Index n)) (xs : List (Fin n)) (T : Fin n → R → Bit) : Prop :=
  ∀ x ∈ xs, Supported E F N B w (false,x) (T x)

def result (F : Funds S) (N : Names n R) (B : Board R) (w : Face (Index n))
    (T : Fin n → R → Bit) (s : S) (b : Drawer) (xs : List (Fin n)) (z : Run (Scan S)) : Prop :=
  z.1.1.1 = b ∧ Charge F s z.1.2.1 z.2 ((4*F.price+33)*xs.length) ∧
  ∃ j : Fin n, z.1.2.2 = j.val ∧ First (wins N B w T) (permitted b xs) j

variable {a : Caption} {y k : ℕ}

theorem stop {t : S} {c : ℕ}
    (yes : tryExit E (i,(b,a),s,y) = ((((b,a),t,k),true),c)) (len : ℕ) :
    go E s b a (len+1) i y = (((b,a),t,k),c+2) := by
  simp only [go,untilFrom,yes,ite_true]

theorem more {t : S} {c : ℕ}
    (no : tryExit E (i,(b,a),s,y) = ((((b,a),t,k),false),c)) (len : ℕ) :
    let z := go E t b a len (i+1) k
    go E s b a (len+1) i y = (z.1,c+3+z.2) := by
  simp only [go,untilFrom,no,Bool.false_eq_true,ite_false]

theorem result.skip {t : S} {z : Run (Scan S)} {c : ℕ}
    (h : result F N B w T t b xs z) (pay : Charge F s t c (4*F.price+30))
    (bad : allowed b x.val = true → ¬ wins N B w T x) :
    result F N B w T s b (x::xs) (z.1,c+3+z.2) := by
  obtain ⟨eq,ch,j,same,first⟩ := h
  refine ⟨eq,(pay.combine ch).pad ?_,j,same,?_⟩
  · dsimp only
    rw [List.length_cons,Nat.mul_succ]
    omega
  cases p : allowed b x.val with
  | false => rwa [permitted_no p]
  | true => rw [permitted_yes p]; exact first.skip (bad p)


theorem search_list (ok : F.valid s) (layout : Listed b base shift i xs)
    (sup : SupportedList E F N B w (permitted b xs) T)
    (existsGood : ∃ x ∈ permitted b xs, wins N B w T x) (old : ℕ) :
    result F N B w T s b xs
      (go E s b (Face.recode address w,base,shift) xs.length i old) := by
  induction xs generalizing s i old with
  | nil => simp [permitted] at existsGood
  | cons x xs ih =>
    rw [List.length_cons]
    let tag := (Face.recode address w,base,shift)
    cases permit : allowed b x.val with
    | false =>
      rw [permitted_no permit] at sup existsGood
      have step := tryExit_no E s b tag i x.val old layout.head permit
      rw [more step]
      have charge : Charge F s s 8 (4*F.price+30) :=
        (Charge.refl ok).pad (by omega)
      exact (ih ok layout.tail sup existsGood old).skip charge (by simp [permit])
    | true =>
      rw [permitted_yes permit] at sup existsGood
      have step := tryExit_yes E s b tag i x.val old layout.head permit
      let t := square E (s,tag.1,false,x.val)
      have scan := (sup x (by simp)).square ok
      have pay : Charge F s t.1.1 (t.2+8) (4*F.price+30) := scan.1.pad (by
        change _ ≤ t.2 + _; omega)
      have iffHit : t.1.2 = true ↔ wins N B w T x := by
        exact scan.2 ▸ decide_eq_true_iff
      change _ = ((((b,tag),t.1.1,x.val),t.1.2),t.2+8) at step
      cases flag : t.1.2 with
      | true =>
        rw [flag] at step
        rw [stop step]
        refine ⟨rfl,pay.pad ?_,x,rfl,?_⟩
        · dsimp only
          rw [List.length_cons,Nat.mul_succ]
          omega
        rw [permitted_yes permit]
        exact First.head _ (iffHit.mp flag)
      | false =>
        have bad : ¬ wins N B w T x := fun pos => Bool.false_ne_true (flag.symm.trans (iffHit.mpr pos))
        rw [flag] at step
        have existsTail : ∃ y ∈ permitted b xs, wins N B w T y := by
          obtain ⟨y,ym,yes⟩ := existsGood
          exact ⟨y,(List.mem_cons.mp ym).resolve_left (by rintro rfl; contradiction),yes⟩
        rw [more step]
        exact (ih pay.valid layout.tail (fun y m => sup y (List.mem_cons_of_mem _ m))
          existsTail x.val).skip pay (fun _ => bad)

end GMP.Panels.Commit
