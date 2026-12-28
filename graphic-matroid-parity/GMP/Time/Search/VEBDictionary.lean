import GMP.Time.Search.VEBIndex

/-!
# Uniform lookup and overwrite contracts
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

variable {w : Index} {h x y : ℕ} {f : Map} {e : Entry} {S : Set ℕ}

theorem Best.eq {z : ℕ} (m : Best S x y) (n : Best S x z) : y = z :=
  le_antisymm (n.last _ m.mem m.le) (m.last _ n.mem n.le)

theorem Holds.put (q : Holds w h S) (lt : e.1 < radix h) :
    let z := VEB.put (w,e)
    Holds z.1 h (insert e.1 S) ∧ (∀ i, z.1.2.value i = if e.1 = i then e.2 else w.2.value i) ∧
      z.2 ≤ 180+369*h := by
  obtain ⟨a,b,v,_,fee⟩ := addKey_spec q.powers q.fits q.tree lt
  have cap : e.1 < w.2.size := lt.trans_eq q.data.symm
  simp only [Prod.mk.eta] at fee
  simp only [VEB.put,q.depth,Cost.bind,Cost.frame,Sparse.cost_setAt cap]
  exact ⟨⟨rfl,by rw [a]; exact q.powers,q.fits.hold b,by rw [Sparse.size_setAt,q.data],v⟩,
    fun i => Sparse.value_setAt cap _ i,by omega⟩

theorem put_spec (m : Maps w h f) (lt : e.1 < radix h) :
    Maps (put (w,e)).1 h (update f e) ∧ (put (w,e)).2 ≤ 180+369*h := by
  obtain ⟨S,q,ready⟩ := m
  obtain ⟨v,data,c⟩ := q.put lt
  refine ⟨⟨_,v,?_⟩,c⟩
  intro x hx xh
  obtain ⟨b,r⟩ := ready x hx xh
  unfold update
  split
  next yes =>
    refine ⟨⟨Set.mem_insert _ _,yes.1,?_⟩,by rw [data,ite_eq_left rfl]⟩
    exact fun z hz le => (Set.mem_insert_iff.mp hz).elim Eq.le (fun s => (b.last z s le).trans yes.2)
  next no =>
    have le := b.le
    have ne : e.1 ≠ (f x).1 := by omega
    refine ⟨⟨Set.mem_insert_of_mem _ b.mem,le,?_⟩,by rw [data,ite_eq_right ne,r]⟩
    intro z hz xz
    rcases Set.mem_insert_iff.mp hz with eq|mem
    · omega
    exact b.last z mem xz

theorem get_spec (m : Maps w h f) (hx : 0 < x) (lt : x < radix h) :
    ∃ d, get (w,x) = ((w,f x),d) ∧ d ≤ 91+151*h := by
  obtain ⟨S,q,ready⟩ := m
  obtain ⟨v,r⟩ := ready x hx lt
  obtain ⟨y,d,t,b,c⟩ := predecessor_spec q.powers (by decide) q.tree lt ⟨_,v.mem,v.le⟩
  rw [b.eq v] at t
  refine ⟨d+26,?_,by omega⟩
  simp only [get,Cost.bind,Cost.frame,q.depth,t,Sparse.probe_eq,ret]
  rw [← q.depth,← r]

theorem seed_spec (h v : ℕ) :
    Maps (seed (h,v)).1 h (fun _ => (1,v)) ∧ (seed (h,v)).2 ≤ 207+378*h := by
  obtain ⟨q,c⟩ := empty_spec h
  obtain ⟨u,d,b⟩ := q.put (e:=(1,v)) (radix_two h)
  simp only [seed,Cost.bind,Cost.frame]
  refine ⟨⟨_,u,?_⟩,by omega⟩
  intro x hx _
  refine ⟨⟨Set.mem_insert _ _,hx,?_⟩,by rw [d,ite_eq_left rfl]⟩
  intro z hz _
  exact (Set.mem_insert_iff.mp hz).elim Eq.le (fun n => (Set.notMem_empty _ n).elim)

end GMP.Search.VEB

