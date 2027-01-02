import Elementary15.Rules

/-! Every metered execution admits an elementary derivation. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Elementary
open NR53 NR15.ScopeAudit

variable {F X Y Z S : Type} [Field F] [DecidableEq F]

private def Complete (p : Code F X Y) :=
  ∀ (q : ℕ), 1 ≤ q → ∀ x, Exec p q x (p.metered q x).1 (p.metered q x).2

private theorem countLoop (p : Code F ((X × ℕ) × S) S) (ok : Complete p)
    (q : ℕ) (h : 1 ≤ q) (x : X) (s : S) (n : ℕ) :
    Exec (.loop p) q ((x,n),s) (iterations (p.metered q) x s n).1
      (iterations (p.metered q) x s n).2 := by
  induction n with
  | zero => exact Exec.loopZero q x s
  | succ n ih => exact Exec.loopStep ih (ok q h _)

private theorem halveSteps (p : Code F (ℤ × S) S) (ok : Complete p)
    (q : ℕ) (h : 1 ≤ q) (z : ℤ) (s : S) :
    Exec (.halveLoop p) q (z,s) (halvings (p.metered q) z s).1
      (halvings (p.metered q) z s).2 := by
  rw [halvings]
  split
  next a => exact Exec.halveNext a (ok q h _) (halveSteps p ok q h (z/2) _)
  next a => exact Exec.halveStop q s a
termination_by z.toNat
decreasing_by omega

private theorem divideSteps (p : Code F X Y) (start : Code F (X × ℕ) (ℕ × S))
    (child : Code F (((X × ℕ) × ℕ) × S) X)
    (join : Code F ((((X × ℕ) × ℕ) × S) × Y) S) (finish : Code F ((X × ℕ) × S) Y)
    (p0 : Complete p) (st : Complete start) (ch : Complete child)
    (jo : Complete join) (fi : Complete finish) (q : ℕ) (h : 1 ≤ q) (d : ℕ) (x : X) :
    let run := descend (p.metered q) (start.metered q) (child.metered q)
      (join.metered q) (finish.metered q)
    Exec (.divide p start child join finish) q (x,d) (run d x).1 (run d x).2 := by
  intro run
  induction d generalizing x with
  | zero => exact Exec.leaf (p0 q h x)
  | succ d ih =>
    let init := start.metered q (x,d)
    let step := fun a : ((X × ℕ) × ℕ) × S =>
      let z := child.metered q a
      let v := run d z.1
      let b := join.metered q (a,v.1)
      (b.1,z.2+v.2+b.2)
    let states := iterations step (x,d) init.1.2
    let arg := fun i => (((x,d),i),(states i).1)
    let c := fun i => child.metered q (arg i)
    let r := fun i => run d (c i).1
    let j := fun i => join.metered q (arg i,(r i).1)
    refine Exec.node (n := init.1.1) (t := init.2)
      (u := (finish.metered q ((x,d),(states init.1.1).1)).2)
      (fun i => (states i).1) (fun i => (states i).2) (fun i => (c i).1)
      (fun i => (r i).1) (fun i => (c i).2) (fun i => (r i).2) (fun i => (j i).2)
      (st q h (x,d)) rfl ?_ ?_ ?_ ?_ (fi q h _)
    · exact fun i _ => ch q h (arg i)
    · exact fun i _ => ih (c i).1
    · exact fun i _ => jo q h (arg i,(r i).1)
    · exact fun _ _ => rfl

/-! A first pass proves the result for code without a scope. A second
pass may use that result, but only on the scope-free code for an entry
and on the scalar boundary copier. -/
private def Supplied (p : Code F X Y) :=
  NoScope p ∨ (∀ {A B : Type} (a : Code F A B), NoScope a → Complete a)

private theorem Supplied.sub {A B : Type} {p : Code F X Y} {u : Code F A B}
    (w : Supplied p) (m : NoScope p → NoScope u) : Supplied u :=
  Or.imp m id w

private theorem execute (p : Code F X Y) (w : Supplied p) : Complete p := by
  induction p with
  | id => exact fun q _ x => .id q x
  | fst => exact fun q _ x => .fst q x
  | snd => exact fun q _ x => .snd q x
  | seq p u ip iu =>
    intro q h x
    exact Exec.seq (ip (w.sub (fun a => a.1)) q h x) (iu (w.sub (fun a => a.2)) q h _)
  | pair p u ip iu =>
    intro q h x
    exact Exec.pair (ip (w.sub (fun a => a.1)) q h x) (iu (w.sub (fun a => a.2)) q h x)
  | branch test p u it ip iu =>
    intro q h x
    have t := it (w.sub (fun a => a.1)) q h x
    simp only [Code.metered]
    split
    next e =>
      rw [e] at t
      exact Exec.yes t (ip (w.sub (fun a => a.2.1)) q h x)
    next e =>
      rw [Bool.eq_false_iff.mpr e] at t
      exact Exec.no t (iu (w.sub (fun a => a.2.2)) q h x)
  | bit c => exact fun q _ x => .bit q x c
  | num c => exact fun q _ x => .num q x c
  | int c => exact fun q _ x => .int q x c
  | lit c => exact fun q _ x => .lit q x c
  | add => exact fun q _ x => .add q x
  | sub => exact fun q _ x => .sub q x
  | mul => exact fun q _ x => .mul q x
  | divSafe =>
    intro q _ x
    simp only [Code.metered]
    split
    next e => exact .divZero q x e
    next e => exact .divideField q x e
  | isZero => exact fun q _ x => .isZero q x
  | plus => exact fun q _ x => .plus q x
  | minus => exact fun q _ x => .minus q x
  | scale => exact fun q _ x => .scale q x
  | half => exact fun q _ x => .half q x
  | clip => exact fun q _ x => .clip q x
  | le => exact fun q _ x => .le q x
  | inc => exact fun q _ x => .inc q x
  | dec => exact fun q _ x => .dec q x
  | times => exact fun q _ x => .times q x
  | quot =>
    intro q _ x
    simp only [Code.metered]
    split
    next e => exact .quotZero q x e
    next e => exact .quotient q x e
  | rem =>
    intro q _ x
    simp only [Code.metered]
    split
    next e => exact .remZero q x e
    next e => exact .remainder q x e
  | lt => exact fun q _ x => .lt q x
  | eq => exact fun q _ x => .eq q x
  | empty => exact fun q _ x => .empty q x
  | get => exact fun q h x => .get q x h
  | put => exact fun q _ x => .put q x
  | loop p ip =>
    rintro q h ⟨⟨x,n⟩,s⟩
    exact countLoop p (ip (w.sub id)) q h x s n
  | halveLoop p ip =>
    rintro q h ⟨z,s⟩
    exact halveSteps p (ip (w.sub id)) q h z s
  | divide p a b c d i j l m k =>
    rintro q h ⟨x,n⟩
    exact divideSteps p a b c d (i (w.sub (fun h => h.1))) (j (w.sub (fun h => h.2.1)))
      (l (w.sub (fun h => h.2.2.1))) (m (w.sub (fun h => h.2.2.2.1)))
      (k (w.sub (fun h => h.2.2.2.2))) q h n x
  | scope reader boundary body ih =>
    rcases w with no|provided
    · exact False.elim no
    rintro j hj ⟨⟨x,w⟩,n⟩
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hj
    let k := (1+q)*(1+reader.charge w)
    have ok : 1 ≤ k := Nat.mul_pos (by omega) (by omega)
    let entry := fun i j l => reader.code.metered (1+q) ((x,i,j,l),w)
    let table := fun i j l => (entry i j l).1
    let b := body.metered k (x,table)
    have copy := provided (ReadAudit.project boundary) (project_noScope _) k ok (b.1,n)
    obtain ⟨_,_,a,_,ev,et⟩ := metered_scope reader boundary body q w n x
    rw [ev,et]
    exact Exec.scope table (fun i j l => (entry i j l).2) rfl
      (fun i j l => provided _ (reader_noScope reader) _ hj ((x,i,j,l),w))
      (fun i j l => (a i j l).2) (ih (Or.inr provided) k ok (x,table)) copy

theorem exec (p : Code F X Y) (q : ℕ) (h : 1 ≤ q) (x : X) :
    Exec p q x (p.metered q x).1 (p.metered q x).2 :=
  execute p (Or.inr fun a simple => execute a (Or.inl simple)) q h x

end NR15.Elementary
