import Tests.OnePlace
import GMP.Time.Search.CityPhase

/-!
# All sites during registration

The extra invariant is ghost data. The state transition, records
appended to the batch and the amortized bound are unchanged.
-/

namespace GMP.Search.City

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site
open Wire Wire.Locker Depot
open scoped Classical
attribute [local irreducible] paint Geometry.Catalog.query

variable {a : Station} {i j d c n t : ℕ} {u v : Signal} {b b' : Office} {x x' : Tickets}
  {y y' : Batch} {α β : Pin} {l : List Ticket} {Z Z' : State} {lives : Signal → Prop}
  {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

def Separated (a : Station) (Z : State) :=
  ∀ i ≤ a.K, Exclusive a.g (Z.office i).z (Z.office i).E

theorem Empty.separated (h : Empty a Z y) : Separated a Z := by
  intro i l
  refine ⟨(h.stable.good i l).wired,?_,?_⟩
  · simp [h.history i l]
  simp [h.history i l]

theorem Separated.install (s : Separated a Z) (k : Exclusive a.g b.z b.E) :
    Separated a (Z.install i b) := by
  intro j l
  by_cases h : j = i
  · subst j
    rw [State.install_here]
    exact k
  rw [State.install_other _ _ h]
  exact s j l

namespace Separated

attribute [local irreducible] touch enter record

theorem visit {M : Directory} (h : Good a i b) (g : a.Valid)
    (s : Exclusive a.g b.z b.E) (m : M[i]? = some b.z.pocket)
    (p : Flight.legal a.N u.2) (clk : b.z.okay u.time) (x : Tickets) (y : Batch) :
    ∃ b' x' y' d, touch (a.key i (a.signal i u),a.scene M x y) =
      (a.scene (M.setIfInBounds i b'.z.pocket) x' y',d) ∧
      Admission a i u b x y b' x' y' ∧ Exclusive a.g b'.z b'.E ∧
      d+due a.g b'.z x' y' ≤ due a.g b.z x y+a.amount := by
  obtain ⟨z,t,w,d,E,e,h',v,L,O,r⟩ := s.run h.ready (h.signal g p) clk x y
  obtain ⟨q,hist,f,clock⟩ := v.timeline h.wired.good.tiling.proper
  have art : Good a i ⟨z,E⟩ :=
    ⟨h',L.toWired,v.small h.small h',q.board.trans h.board,q.film.trans h.film,q.height.trans h.height,v.ranked h.ranked, v.counted h.counted⟩
  refine ⟨⟨z,E⟩,t,w,d+49,touch_eq h m art.board art.film e,
    ⟨art,q,hist,f,clock,v.written h',O⟩,L,?_⟩
  change d+49+due _ z _ _ ≤ _
  rw [← h.tariff]
  omega

theorem apply_all (g : a.Valid) (h : Flight.legal a.N u.2)
    (q : Script a u T) (w : Align T p n)
    (m : Stable a Z) (z₀ : Separated a Z) (s : Rolling u Z p) (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, Each.applyAll record p (a.stage u Z x y) =
      (a.stage u Z' x' y',d) ∧ Stable a Z' ∧
      Transition a u Z x y Z' x' y' ∧ Advanced u a p Z Z' ∧ Separated a Z' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+p.length*(a.amount+2) := by
  induction p generalizing Z x y n with
  | nil =>
    exact ⟨Z,x,y,0,rfl,m,m.skip _ _ _,⟨fun _ e => (names_nil e).elim,fun _ _ => rfl⟩,
      z₀,by simp⟩
  | cons r p ih =>
    by_cases e : r.2.1 = true
    · have i := g.bound (Flight.seen (i:=r.1) ⟨r,w.head,rfl,e⟩ q)
      have k := s r.1 (names_cons.mpr (.inl ⟨rfl,e⟩))
      obtain ⟨b,X,Y,D,j,v,b₀,f⟩ := visit (m.good _ i) g (z₀ _ i) (m.data _ i) h k x y
      have un := w.unique g q e
      obtain ⟨B,C,E,F,j',m',t',r',s',z⟩ := ih w.tail (m.install i v.good) (z₀.install b₀) (s.next un b) X Y
      refine ⟨B,C,E,D+1+F+1,?_,m',(v.transition m i).join t',r'.next e un v,s',?_⟩
      · simp only [Each.applyAll,Cost.bind,record_enabled (b:=b) q w e j,j']
      have := step_bill i b f
      rw [List.length_cons,Nat.add_mul,one_mul]
      omega
    obtain ⟨B,C,E,F,j',m',t',r',s',z⟩ := ih w.tail m z₀ s.tail x y
    refine ⟨B,C,E,1+F+1,?_,m',t',r'.skip e,s',?_⟩
    · simp only [Each.applyAll,Cost.bind,record_kept e,j']
    rw [List.length_cons,Nat.add_mul,one_mul]
    omega

theorem all_rows (g : a.Valid) (h : Flight.legal a.N u.2)
    (q : Script a u T) (m : Stable a Z) (z₀ : Separated a Z) (e : Dated a Z u.time)
    (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, distribute (T,a.stage u Z x y) =
      ((T,a.stage u Z' x' y'),d) ∧ Entry a u Z x y Z' x' y' ∧ Separated a Z' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+4+4*a.steps*(a.amount+5) := by
  have n : Align T T.toList 0 := by simp [Align]
  obtain ⟨B,C,D,F,v,r,t,w,z',b⟩ := apply_all g h q n m z₀ (e.rolling g h q) x y
  refine ⟨B,C,D,F+4+3*T.size,?_,e.enter g h q r t w,z',?_⟩
  · rw [distribute,Each.run_eq,v]
  have len : T.size = 4*a.steps := q.1
  rw [Array.length_toList,len] at b
  rw [len,show a.amount+5=(a.amount+2)+3 by omega,Nat.mul_add]
  omega

attribute [local irreducible] distribute Flight.itinerary

theorem insert (g : a.Valid) (h : Flight.legal a.N u.2) (m : Stable a Z)
    (z₀ : Separated a Z) (e : Dated a Z u.time) (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, arrive (a.request u Z x y) =
      (a.scene Z'.store x' y',d) ∧ Entry a u Z x y Z' x' y' ∧ Separated a Z' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+a.price := by
  obtain ⟨b,q,w⟩ := Flight.itinerary_spec g.layout.toLayout g.incident h a.stride a.steps
    (Nat.succ_pos _)
  obtain ⟨P,Q,R,V,t,z,z',v⟩ := all_rows g h q m z₀ e x y
  let d := (Flight.itinerary (4*a.steps,((a.N,a.K,a.stride,a.steps),u.2),a.board,a.K)).2
  refine ⟨P,Q,R,1+(d+(V+0+1)+1)+1,?_,z,z',?_⟩
  · simp only [arrive,Station.request,Station.settings,Station.stage,Station.scene,
      Station.work,Station.assets,Cost.bind,Cost.frame,Cost.mul,b,ret] at t ⊢
    rw [t]
  unfold Station.price
  unfold d
  omega

end Separated

end GMP.Search.City
