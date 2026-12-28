import GMP.Execution.Loop

/-!
# Ordered expansion of operation traces

One record access expands to consecutive accesses of the same kind.
An expansion never drops an event. The order and multiplicity of
all events other than loads and stores are preserved exactly.
-/

namespace GMP.Execution.ScalarTrace

variable {A B : ℕ} {u v : List Event}

inductive Expands (K : ℕ) : List Event → List Event → Prop where
  | keep (p : 1 ≤ K) (xs : List Event) : Expands K xs xs
  | loads {k : ℕ} (pos : 0 < k) (le : k ≤ K) :
      Expands K [.load] (List.replicate k .load)
  | stores {k : ℕ} (pos : 0 < k) (le : k ≤ K) :
      Expands K [.store] (List.replicate k .store)
  | append {l l' r r' : List Event} :
      Expands K l l' → Expands K r r' → Expands K (l ++ r) (l' ++ r')

def internal : Event → Bool
  | .load | .store => false
  | _ => true

namespace Expands

theorem mono (h : Expands A u v) (le : A ≤ B) : Expands B u v := by
  induction h with
  | keep a xs => exact .keep (a.trans le) xs
  | loads p q => exact .loads p (q.trans le)
  | stores p q => exact .stores p (q.trans le)
  | append _ _ l r => exact .append l r

theorem cons (e : Event) (p : 1 ≤ A) (h : Expands A u v) :
    Expands A (e :: u) (e :: v) :=
  append (keep p [e]) h

theorem sublist (h : Expands A u v) : u.Sublist v := by
  induction h with
  | keep _ _ => exact .refl _
  | loads p _ | stores p _ =>
    exact List.sublist_replicate_iff.mpr ⟨1,p,rfl⟩
  | append _ _ l r => exact l.append r

private theorem only_access (e : Event) (q : internal e = false) (k : ℕ) :
    (List.replicate k e).filter internal = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.filter_cons,q,ih]; rfl

theorem filter (h : Expands A u v) :
    v.filter internal = u.filter internal := by
  induction h with
  | keep _ _ => rfl
  | loads => exact only_access .load rfl _
  | stores => exact only_access .store rfl _
  | append _ _ l r => rw [List.filter_append,List.filter_append,l,r]

theorem upper (h : Expands A u v) : v.length ≤ A*u.length := by
  induction h with
  | keep pos xs => exact Nat.le_mul_of_pos_left _ pos
  | loads _ b | stores _ b => simpa using b
  | append _ _ l r =>
    rw [List.length_append,List.length_append,Nat.mul_add]
    exact Nat.add_le_add l r

end Expands

end GMP.Execution.ScalarTrace


/-! # Cost comparisons preserved by composition and branching -/

namespace GMP.Execution.ScalarTrace

variable {X Y Z W : Type}

/-- Equal results with ordered expansion at bounded multiplicity. -/
structure Between (A : ℕ) (p q : Log X) : Prop where
  result : q.1 = p.1
  events : Expands A p.2 q.2

theorem Between.lower {A : ℕ} {p q : Log X} (h : Between A p q) :
    p.2.length ≤ q.2.length := h.events.sublist.length_le

theorem Between.upper {A : ℕ} {p q : Log X} (h : Between A p q) :
    q.2.length ≤ A*p.2.length := h.events.upper

def Same (p q : X → Log Y) := ∃ A, 1 ≤ A ∧ ∀ x, Between A (p x) (q x)

variable {p q : X → Log Y} {f g : Y → Log Z} {A B : ℕ}

theorem Between.mono {x y : Log X} (h : Between A x y) (e : A ≤ B) :
    Between B x y :=
  ⟨h.result,h.events.mono e⟩

theorem Same.refl (p : X → Log Y) : Same p p :=
  ⟨1,le_rfl,fun _ => ⟨rfl,.keep le_rfl _⟩⟩

theorem Same.input (h : Same p q) (v : W → X) :
    Same (fun x => p (v x)) (fun x => q (v x)) := by
  obtain ⟨a,b,k⟩ := h
  exact ⟨a,b,fun x => k (v x)⟩

theorem Same.after (h : Same p q) (v : X → Y → Z) :
    Same (fun x => post (p x) (v x)) (fun x => post (q x) (v x)) := by
  obtain ⟨a,b,k⟩ := h
  exact ⟨a,b,fun x => ⟨congrArg (v x) (k x).result,(k x).events⟩⟩

theorem Same.frame (h : Same p q) : Same (carry (W := W) p) (carry q) :=
  (h.input (Prod.snd : W × X → X)).after fun z => Prod.mk z.1

theorem Between.join {a b : Log X} {u v : X → Log Y}
    (r : 1 ≤ A) (h : Between A a b) (k : ∀ x, Between A (u x) (v x)) :
    Between A (Execution.join a u) (Execution.join b v) := by
  have tail := k a.1
  simp only [Execution.join,h.result]
  exact ⟨tail.result, h.events.append (.cons .assign r tail.events)⟩

theorem Same.bind {a b : X × Y → Log Z} (h : Same p q) (k : Same a b) :
    Same (fun x => join (p x) (fun y => a (x,y)))
      (fun x => join (q x) (fun y => b (x,y))) := by
  obtain ⟨i,w,l⟩ := h
  obtain ⟨j,_,v⟩ := k
  have r := w.trans (Nat.le_add_right i j)
  exact ⟨i+j,r,fun x => ((l x).mono (Nat.le_add_right i j)).join r
    (fun y => (v (x,y)).mono (Nat.le_add_left j i))⟩

theorem Same.pipe (h : Same p q) (k : Same f g) :
    Same (fun x => join (p x) f) (fun x => join (q x) g) :=
  h.bind (k.input (Prod.snd : X × Y → Y))

theorem Between.choose {a b : Log Bool} {u v s t : Unit → Log X}
    (r : 1 ≤ A) (h : Between A a b)
    (l : Between A (u ()) (v ())) (k : Between A (s ()) (t ())) :
    Between A (Execution.choose a u s) (Execution.choose b v t) := by
  have e : Between A (if a.1 then u () else s ()) (if a.1 then v () else t ()) := by
    split <;> assumption
  simp only [Execution.choose,h.result]
  exact ⟨e.result, h.events.append (.cons .guard r e.events)⟩

theorem Same.branch {a b : X → Log Bool} {s t : X → Log Y}
    (h : Same a b) (l : Same p q) (k : Same s t) :
    Same (fun x => choose (a x) (fun _ => p x) (fun _ => s x))
      (fun x => choose (b x) (fun _ => q x) (fun _ => t x)) := by
  obtain ⟨i,w,h⟩ := h
  obtain ⟨j,_,l⟩ := l
  obtain ⟨k,_,v⟩ := k
  have r : 1 ≤ i+j+k := by omega
  exact ⟨i+j+k,r,fun x => ((h x).mono (by omega : i ≤ i+j+k)).choose r
    ((l x).mono (by omega)) ((v x).mono (by omega))⟩

end GMP.Execution.ScalarTrace

/-! # Scalarization follows the same loop indices and exit flags -/

namespace GMP.Execution.ScalarTrace

variable {X : Type} {A : ℕ}

theorem ordinary {p q : ℕ × X → Log X} (pos : 1 ≤ A)
    (ok : ∀ x, Between A (p x) (q x)) (n i : ℕ) (x : X) :
    Between A (repeatFrom p n i x) (repeatFrom q n i x) := by
  induction n generalizing i x with
  | zero => exact ⟨rfl,.keep pos _⟩
  | succ n ih =>
    obtain ⟨eq,h⟩ := ok (i,x)
    obtain ⟨same,k⟩ := ih (i+1) (p (i,x)).1
    simp only [repeatFrom,eq]
    exact ⟨same,.cons .guard pos (h.append (.cons .arithmetic pos k))⟩

theorem flag {p q : ℕ × X → Log (X × Bool)} (pos : 1 ≤ A)
    (ok : ∀ x, Between A (p x) (q x)) (n i : ℕ) (x : X) :
    Between A (stopFrom p n i x) (stopFrom q n i x) := by
  induction n generalizing i x with
  | zero => exact ⟨rfl,.keep pos _⟩
  | succ n ih =>
    obtain ⟨eq,h⟩ := ok (i,x)
    simp only [stopFrom,eq]
    split
    · exact ⟨rfl,.cons .guard pos (h.append (.keep pos _))⟩
    obtain ⟨same,k⟩ := ih (i+1) (p (i,x)).1.1
    exact ⟨same,.cons .guard pos (h.append (.cons .guard pos (.cons .arithmetic pos k)))⟩

theorem Same.loop {p q : ℕ × X → Log X} (h : Same p q) (n : X → ℕ) :
    Same (fun x => repeatFrom p (n x) 0 x) (fun x => repeatFrom q (n x) 0 x) := by
  obtain ⟨i,w,v⟩ := h
  exact ⟨i,w,fun x => ordinary w v (n x) 0 x⟩

theorem Same.untilFlag {p q : ℕ × X → Log (X × Bool)} (h : Same p q) (n : X → ℕ) :
    Same (fun x => stopFrom p (n x) 0 x) (fun x => stopFrom q (n x) 0 x) := by
  obtain ⟨i,w,v⟩ := h
  exact ⟨i,w,fun x => flag w v (n x) 0 x⟩

end GMP.Execution.ScalarTrace
