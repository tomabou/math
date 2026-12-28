import GMP.Queries.Digit.Reduction

/-!
# Dynamic changes to ordered groups

The edit trace records insertions, deletions and their concatenation.
Its numeral bounds the number of affected occurrences, including
repeated occurrences carrying the same original row.
-/

namespace GMP.Queries.Digit

variable {A R : Type}

def All (P : A → Prop) (s : List A) := ∀ a ∈ s, P a

inductive Edits (P : A → Prop) : List A → List A → ℕ → Prop where
  | refl (s : List A) : Edits P s s 0
  | insert (l r : List A) (a : A) (ok : All P (l++a::r)) :
      Edits P (l++r) (l++a::r) 1
  | trans {x y z : List A} {n m : ℕ} :
      Edits P x y n → Edits P y z m → Edits P x z (n+m)
  | symm {x y : List A} {n : ℕ} : Edits P x y n → Edits P y x n
  | mono {x y : List A} {n m : ℕ} : Edits P x y n → n ≤ m → Edits P x y m

/-- One contiguous replacement, of total size at most n. -/
def Local (x y : List A) (n : ℕ) : Prop :=
  ∃ l r a b : List A, x = l++(a++r) ∧ y = l++(b++r) ∧ a.length+b.length ≤ n

variable {P : A → Prop} {x y z : List A} {n m : ℕ}

theorem Local.refl (x : List A) (n : ℕ) : Local x x n :=
  ⟨x,[],[],[],by simp,by simp,by simp⟩

theorem Local.whole (h : x.length + y.length ≤ n) : Local x y n :=
  ⟨[],[],x,y,by simp,by simp,h⟩

theorem Local.pre (e : Local x y n) (t : List A) : Local (t++x) (t++y) n := by
  obtain ⟨l,r,a,b,rfl,rfl,h⟩ := e
  exact ⟨t++l,r,a,b,by simp,by simp,h⟩

theorem Local.post (e : Local x y n) (t : List A) : Local (x++t) (y++t) n := by
  obtain ⟨l,r,a,b,rfl,rfl,h⟩ := e
  exact ⟨l,r++t,a,b,by simp,by simp,h⟩

theorem Edits.block (l r a : List A) (ok : All P (l++(a++r))) :
    Edits P (l++r) (l++(a++r)) a.length := by
  induction a with
  | nil => exact .refl _
  | cons x a ih =>
    have h : All P (l++(a++r)) := by
      intro b hb
      apply ok
      simp only [List.mem_append,List.cons_append,List.mem_cons] at hb ⊢
      exact hb.imp_right Or.inr
    exact (ih h).trans (.insert _ _ _ ok)

theorem Local.path (e : Local x y n) (a : All P x) (b : All P y) :
    Edits P x y n := by
  obtain ⟨l,r,u,v,rfl,rfl,h⟩ := e
  exact .mono (.trans (Edits.block l r u a).symm (Edits.block l r v b)) h

theorem Edits.pre (e : Edits P x y n) (t : List A) (ok : All P t) :
    Edits P (t++x) (t++y) n := by
  induction e with
  | refl => exact .refl _
  | insert l r a h =>
    rw [← List.append_assoc,← List.append_assoc]
    apply Edits.insert
    rw [List.append_assoc,All,List.forall_mem_append]
    exact ⟨ok,h⟩
  | trans _ _ u v => exact u.trans v
  | symm _ u => exact u.symm
  | mono _ k u => exact u.mono k

theorem Edits.post (e : Edits P x y n) (t : List A) (ok : All P t) :
    Edits P (x++t) (y++t) n := by
  induction e with
  | refl => exact .refl _
  | insert l r a h =>
    rw [List.append_assoc,List.append_assoc,List.cons_append]
    apply Edits.insert
    rw [← List.cons_append,← List.append_assoc,All,List.forall_mem_append]
    exact ⟨h,ok⟩
  | trans _ _ u v => exact u.trans v
  | symm _ u => exact u.symm
  | mono _ k u => exact u.mono k

theorem Edits.erase_guard (e : Edits P x y n) : Edits (fun _ => True) x y n := by
  induction e with
  | refl => exact .refl _
  | insert => exact .insert _ _ _ (fun _ _ => trivial)
  | trans _ _ u v => exact u.trans v
  | symm _ u => exact u.symm
  | mono _ k u => exact u.mono k

theorem Edits.both {a b : List A}
    (e : Edits (fun _ => True) x y n) (d : Edits (fun _ => True) a b m) :
    Edits (fun _ => True) (x++a) (y++b) (n+m) :=
  (e.post _ (fun _ _ => trivial)).trans (d.pre _ (fun _ _ => trivial))

theorem local_flatMap {B : Type} {f g : B → List A} (s : List B) (k : B)
    (same : ∀ i, i ≠ k → f i = g i) (here : Local (f k) (g k) n) (hs : s.Nodup) :
    Local (s.flatMap f) (s.flatMap g) n := by
  induction s with
  | nil => exact Local.refl _ _
  | cons i s ih =>
    rw [List.nodup_cons] at hs
    rw [List.flatMap_cons,List.flatMap_cons]
    by_cases e : i = k
    · subst i
      have eq : s.flatMap f = s.flatMap g :=
        List.flatMap_congr (fun b hb => same b (fun h => hs.1 (h ▸ hb)))
      rw [eq]
      exact here.post _
    · rw [same i e]
      exact (ih hs.2).pre _

end GMP.Queries.Digit
