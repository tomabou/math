import GMP.Time.Search.DocketEnroll

/-!
# Sparse storage for the miniature graph of each history row
-/

namespace GMP.Search.Folio

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

abbrev File (X : Type) := Kit × Sparse × Array (Node X)
abbrev Loan (X : Type) := ℕ × Sparse × Array (Node X)
abbrev Visit (X : Type) := Loan X × Shelf X

def obtainRow (p : Library X) (z : File X × ℕ) : Run (Visit X) :=
  Cost.bind (Sparse.probe (z.1.2.1,z.2)) fun i =>
  Cost.bind (Cost.frame p.create ((z.2,i,z.1.2),z.1.1)) fun t =>
  let s := t.1.2.2
  Cost.branch (Cost.eq t.1.2.1 0) (fun _ =>
    Cost.bind (Cost.size s.2) fun j =>
    Cost.bind (Cost.add j 1) fun h =>
    Cost.bind (Cost.frame Sparse.setAt ((j,s.2,t.2),s.1,t.1.1,h)) fun y =>
    ret ((y.1.1,y.2,y.1.2.1),y.1.2.2)) (fun _ =>
    Cost.bind (Cost.sub t.1.2.1 1) fun j =>
    Cost.bind (Cost.frame Cost.exchangeCell ((j,s.1,t.2.1),j,s.2,t.2.2)) fun y =>
    ret ((y.1.1,y.1.2.1,y.2.1),y.1.2.2,y.2.2))

def saveRow (z : Visit X) : Run (File X) :=
  Cost.bind (Cost.size z.1.2.2) fun j =>
  Cost.branch (Cost.eq z.1.1 j)
    (fun _ =>
      Cost.bind (Cost.frame Cost.appendCell ((z.2.1,z.1.2.1),z.1.2.2,z.2.2)) fun y =>
      ret (y.1.1,y.1.2,y.2))
    (fun _ =>
      Cost.bind (Cost.frame Cost.exchangeCell ((z.2.1,z.1.2.1),z.1.1,z.1.2.2,z.2.2)) fun y =>
      ret (y.1.1,y.1.2,y.2.1))

theorem exchange (p : Library X) : Checked Bit (Cost.exchangeCell (Y:=Node X)) :=
  .exchangeCell p.cells

theorem append (p : Library X) : Checked Bit (Cost.appendCell (Y:=Node X)) :=
  .appendCell p.cells

theorem obtainChecked (p : Library X) : Checked Bit (obtainRow p) := by
  unfold obtainRow
  certify_cost [Sparse.probe_checked (F:=Bit),p.create_checked,Sparse.setAt_checked (F:=Bit),
    exchange p]

theorem saveChecked (p : Library X) : Checked Bit (saveRow (X:=X)) := by
  unfold saveRow
  certify_cost [exchange p,append p]

variable {X Y D : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {m : Sparse} {a : Array (Node X)} {t : Kit} {b y : Node X}
  {k i j n r K h f g u : ℕ} {v : Bool}
  

def delta (p : Library X) (_t : Kit) := (p.service.fresh ()).2 + 13

theorem new_cost (p : Library X) (_d : Kit.Valid k t) (w : 0 < k) :
    delta p t ≤ p.service.price+13 :=
  Nat.add_le_add_right (p.service.init w (fun _ => default)).2 13

def vacant (p : Library X) (t : Kit) (m : Sparse) (a : Array (Node X)) (g : ℕ) : Visit X :=
  ((a.size,Hub.update m g (a.size+1),a),t,p.newNode t)

def pulled (p : Library X) (t : Kit) (m : Sparse) (a : Array (Node X)) (i : ℕ)
    (b : Node X) : Visit X :=
  ((i,m,a.setIfInBounds i (p.newNode t)),t,b)

theorem obtain_new (w : g < m.size) (u : m.value g = 0) :
    obtainRow p ((t,m,a),g) = (vacant p t m a g,delta p t + 69) := by
  simp only [obtainRow,Sparse.probe_eq,Cost.bind,Cost.frame,p.create_eq,Cost.branch,
    Cost.eq,u,decide_true,ite_true,Cost.size,Cost.add,Hub.set_eq w,ret,vacant,
    Prod.mk.injEq,true_and,delta]
  omega

end GMP.Search.Folio

/-!
# Lookup, attachment and overwrite in the row file
-/

namespace GMP.Search.Folio

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X Y D : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {m : Sparse} {a : Array (Node X)} {t : Kit} {b y : Node X}
  {k i j n r K h f g u : ℕ} {v : Bool}
  
theorem obtain_old (w : m.value g = i+1) (e : a[i]? = some b) :
    obtainRow p ((t,m,a),g) = (pulled p t m a i b,delta p t + 36) := by
  obtain ⟨d,rfl⟩ := getElem?_eq_some_iff.mp e
  simp [obtainRow,Sparse.probe_eq,Cost.bind,Cost.frame,p.create_eq,Cost.branch,Cost.eq,
    w,Cost.sub,Cost.exchangeCell,d,Array.setIfInBounds,ret,pulled,delta]
  omega

theorem save_new (s : Shelf X) :
    saveRow ((a.size,m,a),s) = ((s.1,m,a.push s.2),9) := by
  simp [saveRow,Cost.bind,Cost.size,Cost.branch,Cost.eq,Cost.frame,Cost.appendCell,ret]

theorem save_old (s : Shelf X) (e : i < a.size) :
    saveRow ((i,m,a.setIfInBounds i b),s) = ((s.1,m,a.setIfInBounds i s.2),10) := by
  simp [saveRow,Cost.bind,Cost.size,Cost.branch,Cost.eq,Cost.frame,Cost.exchangeCell,
    e,e.ne,Array.setIfInBounds,ret]

def At (p : Library X) (k : ℕ) (v : Bool) (m : Sparse) (a : Array (Node X))
    (t : Kit) (g : ℕ) (q : Card) :=
  (m.value g = 0 ∧ q = blank k v) ∨
    ∃ i z, m.value g = i+1 ∧ a[i]? = some z ∧ Held p q (t,z)

def Fresh (m : Sparse) (K : ℕ) :=
  ∀ ⦃i j⦄, i < K → j < K → m.value i ≠ 0 → m.value i = m.value j → i = j

structure Good (p : Library X) (k K : ℕ) (v : Bool) (q : ℕ → Card) (z : File X) : Prop where
  table : Kit.Valid k z.1
  pos : 0 < k
  size : z.2.1.size = K
  ready : ∀ g < K, At p k v z.2.1 z.2.2 z.1 g (q g)
  fresh : Fresh z.2.1 K

variable {Q : ℕ → Card} {w : File X}

theorem Good.bound (h : Good p k K v Q w) (u : g < K) :
    w.2.1.value g ≤ w.2.2.size := by
  rcases h.ready _ u with a|⟨i,b,r,e,_⟩
  · rw [a.1]; exact Nat.zero_le _
  rw [r]
  exact (getElem?_eq_some_iff.mp e).1

theorem Good.held (h : Good p k K v Q w) (u : g < K) :
    ∃ s, s.1 = w.1 ∧ Held p (Q g) s := by
  rcases h.ready _ u with a|⟨i,b,_,_,t⟩
  · rw [a.2]
    exact ⟨_,rfl,Docket.create p v h.table h.pos⟩
  exact ⟨_,rfl,t⟩

end GMP.Search.Folio

/-!
# The unique address of each occupied row
-/

namespace GMP.Search.Folio

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X Y D : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {m : Sparse} {a : Array (Node X)} {t : Kit} {b y : Node X}
  {k i j n r K h f g u : ℕ} {v : Bool}
  {Q : ℕ → Card} {w : File X}

theorem Good.freshened (d : Good p k K v Q (t,m,a)) (b : g < K) :
    Fresh (Hub.update m g (a.size+1)) K := by
  have e : g < m.size := d.size.symm ▸ b
  intro i j u c nz p
  by_cases h : g = i
  · subst i
    by_contra ne
    rw [Hub.update_at e,Hub.update_other e _ ne] at p
    exact (d.bound c).not_gt p.le
  rw [Hub.update_other e _ h] at nz p
  by_cases l : g = j
  · subst j
    rw [Hub.update_at e] at p
    exact ((d.bound u).not_gt p.ge).elim
  rw [Hub.update_other e _ l] at p
  exact d.fresh u c nz p

theorem Good.extend (d : Good p k K v Q (t,m,a)) (u : g < K) (y : Held p q (t,b)) :
    Good p k K v (Function.update Q g q)
      (t,Hub.update m g (a.size+1),a.push b) := by
  have eq : m.size = K := d.size
  have e : g < m.size := eq.symm ▸ u
  refine ⟨d.table,d.pos,(Hub.update_size _ _ _).trans eq,?_,d.freshened u⟩
  intro i z
  change At p k v (Hub.update m g (a.size+1)) (a.push b) t i _
  unfold At
  by_cases w : g = i
  · subst i
    rw [Function.update_self]
    exact .inr ⟨_,b,Hub.update_at e _,by simp,y⟩
  rw [Function.update_of_ne (Ne.symm w),Hub.update_other e _ w]
  rcases d.ready i z with h|⟨j,s,r,o,f⟩
  · exact .inl h
  have l : j < a.size := (getElem?_eq_some_iff.mp o).1
  exact .inr ⟨j,s,r,by rw [Array.getElem?_push,ite_eq_right l.ne]; exact o,f⟩

theorem Good.replace (d : Good p k K v Q (t,m,a)) (u : g < K) (e : m.value g = i+1)
    (h : i < a.size) (y : Held p q (t,b)) :
    Good p k K v (Function.update Q g q) (t,m,a.setIfInBounds i b) := by
  refine ⟨d.table,d.pos,d.size,?_,d.fresh⟩
  intro j z
  change At p k v m (a.setIfInBounds i b) t j _
  by_cases w : g = j
  · subst j
    rw [Function.update_self]
    exact .inr ⟨_,_,e,by simp [Array.setIfInBounds,h],y⟩
  rw [Function.update_of_ne (Ne.symm w)]
  rcases d.ready j z with f|⟨k,s,r,o,l⟩
  · exact .inl f
  have nz : m.value g ≠ 0 := by simp [e]
  have ne : i ≠ k := by
    rintro rfl
    exact w (d.fresh u z nz (e.trans r.symm))
  exact .inr ⟨k,s,r,by simpa [Array.setIfInBounds,h,ne,ne.symm] using o,l⟩

end GMP.Search.Folio

/-!
# Running a job on one mutable row
-/

namespace GMP.Search.Folio

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X Y D : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {m : Sparse} {a : Array (Node X)} {t : Kit} {b y : Node X}
  {k i j n r K h f g u : ℕ} {v : Bool}
  {Q : ℕ → Card} {w : File X}

theorem Good.borrow (d : Good p k K v Q w) (u : g < K) :
    ∃ l z n, obtainRow p (w,g) = ((l,z),n) ∧ z.1 = w.1 ∧ Held p (Q g) z ∧
      n ≤ p.service.price+82 ∧
      ∀ q' z', z'.1 = z.1 → Held p q' z' →
        ∃ w' f, saveRow (l,z') = (w',f) ∧ f ≤ 10 ∧
          Good p k K v (Function.update Q g q') w' ∧ w'.1 = w.1 := by
  rcases w with ⟨t,m,a⟩
  have cheap := new_cost p d.table d.pos
  change delta p t ≤ _ at cheap
  rcases d.ready _ u with ⟨h,b⟩|⟨i,z,h,l,c⟩
  · have e : g < m.size := d.size.symm ▸ u
    refine ⟨_,_,_,obtain_new e h,rfl,?_,by omega,?_⟩
    · rw [b]
      exact Docket.create p v d.table d.pos
    rintro q ⟨t',y⟩ (eq : t' = t) k
    subst t'
    exact ⟨_,_,save_new _,by decide,d.extend u k,rfl⟩
  have b : i < a.size := (getElem?_eq_some_iff.mp l).1
  refine ⟨_,_,_,obtain_old h l,rfl,c,by omega,?_⟩
  rintro q ⟨t',y⟩ (eq : t' = t) k
  subst t'
  exact ⟨_,_,save_old _ b,le_rfl,d.replace u h b k,rfl⟩

abbrev Job (X D Y : Type) := Routine Bit (Shelf X × D) (Shelf X × Y)

def run (p : Library X) (f : Job X D Y) (z : File X × ℕ × D) :=
  Cost.bind (Cost.frame (obtainRow p) (z.2.2,z.1,z.2.1)) fun t =>
  Cost.bind (Cost.frame f.run (t.2.1,t.2.2,t.1)) fun y =>
  Cost.bind (Cost.frame saveRow (y.2.2,y.1,y.2.1)) fun w =>
  ret (w.2,w.1)

theorem run_checked (p : Library X) (f : Job X D Y) : Checked Bit (run p f) := by
  unfold run
  certify_cost [obtainChecked p,f.checked,saveChecked p]

attribute [local irreducible] obtainRow saveRow

def charge (p : Library X) := p.service.price+95

theorem run_spec (d : Good p k K v Q w) (u : g < K) (f : Job X D Y) (x : D)
    {P : Card → Y → ℕ → Prop}
    (step : ∀ z, Held p (Q g) z → ∃ q z' y n,
      f.run (z,x) = ((z',y),n) ∧ z'.1 = z.1 ∧ Held p q z' ∧ P q y n) :
    ∃ w' q y n h, run p f (w,g,x) = ((w',y),n+h) ∧ h ≤ charge p ∧
      Good p k K v (Function.update Q g q) w' ∧ w'.1 = w.1 ∧ P q y n := by
  obtain ⟨l,z,j,b,_,c,s,o⟩ := d.borrow u
  obtain ⟨q,z',y,n,r,e,t,a⟩ := step _ c
  obtain ⟨w',i,v,h,g,k⟩ := o q z' e t
  refine ⟨w',q,y,n,j+i+3,?_,by unfold charge; omega,g,k,a⟩
  simp only [run,Cost.bind,Cost.frame,b,r,v,ret,Prod.mk.injEq,true_and]
  omega

end GMP.Search.Folio

/-!
# The reserve of all active and retired rows
-/

namespace GMP.Search.Folio

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Desk Docket

variable {X Y D : Type} {p : Library X} {q q' : Card} {s z : Shelf X}
  {m : Sparse} {a : Array (Node X)} {t : Kit} {b y : Node X}
  {k i j n r K h f g u : ℕ} {v : Bool}
  {Q : ℕ → Card} {w : File X}

def extra (z : Kit × Sparse) : Run ((Kit × Sparse) × Array (Node X)) :=
  Cost.frame Cost.newArray (z,())

theorem extra_checked (p : Library X) : Checked Bit (extra (X:=X)) :=
  .input (p:=fun z : Kit × Sparse => (z,())) (q:=Cost.frame Cost.newArray)
    (.save .unit (.lit .unit ())) (.frame (.newArray p.cells))

def empty (z : Kit × ℕ) : Run (File X) :=
  Cost.bind (Cost.frame Sparse.reserve (z.1,z.2)) fun a =>
  Cost.bind (extra a) fun b =>
  ret (b.1.1,b.1.2,b.2)

theorem empty_checked (p : Library X) : Checked Bit (empty (X:=X)) := by
  unfold empty
  certify_cost [Sparse.reserve_checked (F:=Bit),extra_checked p]

def unused (t : Kit) (K : ℕ) : File X := (t,Hub.fresh K,#[])

theorem empty_eq (t : Kit) (K : ℕ) : empty (X:=X) (t,K) = (unused t K,11) := rfl

theorem unused_good (p : Library X) (v : Bool) (K : ℕ) (w : Kit.Valid k t) (e : 0 < k) :
    Good p k K v (fun _ => blank k v) (unused t K) :=
  ⟨w,e,rfl,fun _ _ => .inl ⟨rfl,rfl⟩,fun _ _ _ _ h => (h rfl).elim⟩

noncomputable def reserve (K r : ℕ) (Q : ℕ → Card) :=
  ∑ i ∈ Finset.range K, amount (Q i) r

theorem reserve_zero (K k r : ℕ) (v : Bool) :
    reserve K r (fun _ => blank k v) = 0 := by simp [reserve,blank_amount]

theorem reserve_eq (w : g < K) (q : Card) (Q : ℕ → Card) (r : ℕ) :
    reserve K r (Function.update Q g q) + amount (Q g) r = reserve K r Q + amount q r := by
  let F (Q : ℕ → Card) i := amount (Q i) r
  let R := Function.update Q g q
  have t := Finset.mem_range.mpr w
  have y : ∑ i ∈ (Finset.range K).erase g, F R i =
      ∑ i ∈ (Finset.range K).erase g, F Q i := by
    apply Finset.sum_congr rfl
    intro i e
    simp only [F,R,Function.update_of_ne (Finset.mem_erase.mp e).1]
  change (∑ i ∈ Finset.range K, F R i)+_ = (∑ i ∈ Finset.range K, F Q i)+_
  rw [← Finset.sum_erase_add _ (F R) t,← Finset.sum_erase_add _ (F Q) t,y]
  change _+amount (Function.update Q g q g) r + _ = _+amount (Q g) r + _
  rw [Function.update_self]
  omega

end GMP.Search.Folio

