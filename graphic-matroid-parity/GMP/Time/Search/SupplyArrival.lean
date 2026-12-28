import GMP.Time.Search.MorningFinish

/-!
# A second potential for ticket counts, independent of the relay wiring bill
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y y' : Batch}  {q : Ink} {x x' : Tickets}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {f : Four} {c n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

structure IndexedRows (z : Rack) : Prop where
  width : z.rows.size = z.site.tree.count
  storage : ∀ j, z.site.tree.leaf j → z.rows[j]? = some (data z.site j (z.entries j))

theorem IndexedRows.advance (u : IndexedRows z) (h : Cut g z i w)
    (m : Canopy.Store) (b : VEB.Index) : IndexedRows (settled z i w m b) := by
  have e : (z.rows.setIfInBounds i vacant).size = z.site.tree.count := by simp [u.width]
  refine ⟨(extend_size _ e _ _).trans (Canopy.Tree.split_count ..).symm,?_⟩
  intro j l
  change (expanded z i w)[j]? =
    some (data (z.site.expand i w) j (keep (z.site.expand i w) j z.history))
  rw [expanded,extend_read _ e]
  change (z.site.expand i w).tree.leaf j at l
  rcases leaf_cases h.leaf.1 l with ⟨a,r⟩|⟨t,d,rfl⟩
  · rw [ite_eq_right (show ¬(z.site.tree.count ≤ j ∧ j < z.site.tree.count + 5)
        from fun t => (not_le.mpr a.1.2) t.1),Array.getElem?_setIfInBounds,
      ite_eq_right r,Frame.keep h.adjust.toPrefix a.1,Frame.data h.adjust.toPrefix a.1]
    exact u.storage j a
  rw [ite_eq_left (show z.site.tree.count ≤ z.site.tree.count+t ∧
      z.site.tree.count+t < z.site.tree.count+5 by omega),h.copied (h.child d)]

def tokensDue (g : Rates) (z : Rack) := 10 * tax g.threshold z.rows

theorem note_bound (a : Site) (x : Tickets) (i : ℕ) (L : List Piece) :
    (keepNote x a i (keep a i L)).size ≤ x.size + L.length := by
  simp only [keepNote,List.size_toArray,List.length_append,Array.length_toList,List.length_map]
  exact Nat.add_le_add_left (List.length_filter_le ..) _

theorem issue_bound (a : Site) (x : Tickets) (i : ℕ) (L : List Piece) (t : ℕ) :
    (issue a i x L t).size ≤ x.size+t*L.length := by
  induction t with
  | zero => simp [issue]
  | succ t ih =>
    rw [issue,Nat.succ_mul]
    exact (note_bound ..).trans (by omega)

theorem draft_bound (z : Rack) (p : Piece) (f : Four) (x : Tickets) (t : ℕ) :
    (draft z p f x t).size ≤ x.size + t := by
  induction t with
  | zero => simp [draft]
  | succ t ih =>
    rw [draft]
    split
    · omega
    exact (note_bound ..).trans (by simp only [List.length_cons,List.length_nil]; omega)

end GMP.Search.Depot

/-!
# Separating copied-ticket mass from table-free scalar work
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y y' : Batch}  {q : Ink} {x x' : Tickets}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {f : Four} {c n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

theorem cut_due (u : IndexedRows z) (h : Cut g z i w) (m : Canopy.Store)
    (b : VEB.Index) (x : Tickets) :
    (copied z i w x).size + tokensDue g (settled z i w m b) ≤ x.size + tokensDue g z := by
  have q : tax g.threshold (expanded z i w)+g.threshold ≤ tax g.threshold z.rows := by
    rw [expanded,h.extended _ le_rfl]
    apply tax_release (u.storage i h.leaf)
    simpa [data,Rack.tokens] using h.heavy
  have v := (z.held i).trans h.upper
  have m' := h.enough
  have j : (copied z i w x).size ≤ x.size + 5*(z.entries i).length := issue_bound ..
  change _ + 10*tax g.threshold (expanded z i w) ≤ x.size + 10*tax g.threshold z.rows
  omega

theorem Cuts.tokens (h : Cuts g c z x y z' x' y') (m : IndexedRows z) :
    IndexedRows z' ∧ x'.size + tokensDue g z' ≤ x.size + tokensDue g z := by
  induction h with
  | nil => exact ⟨m,le_rfl⟩
  | step w idx _ cut _ _ ih =>
    exact ⟨ih.1.advance cut w idx,(cut_due ih.1 cut _ _ _).trans ih.2⟩

theorem deposit_due
    (h : d+due g (z.withPiece u p) (draft z p f x 4) y' ≤
         due g z x y + 68291 + 96*rate g z.site)
    (w : Added y y' mute) :
    (draft z p f x 4).size + tokensDue g (z.withPiece u p) ≤
      x.size + tokensDue g z + 700000 := by
  obtain ⟨l,seq,_⟩ := w
  have h₀ := congrArg List.length seq
  rw [List.length_append,Array.length_toList,Array.length_toList] at h₀
  have l₁ := (draft_prefix z p f x 4).length_le
  rw [Array.length_toList,Array.length_toList] at l₁
  have l₂ := draft_bound z p f x 4
  have pos : 0 < rate g z.site := Nat.succ_pos _
  have h₁ : tax g.threshold u ≤ tax g.threshold z.rows+68387 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    simp only [due,credit,Rack.withPiece] at h
    rw [Nat.add_mul]
    omega
  change _ + 10*tax g.threshold u ≤ _ + 10*tax g.threshold z.rows + _
  omega

end GMP.Search.Depot

/-!
# Two simultaneous bounds for one insertion
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d t : ℕ} {g : Rates} {z z' : Rack} {w : Canopy.Plan} {k : TypeId} {y y' : Batch}  {q : Ink} {x x' : Tickets}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {f : Four} {c n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

attribute [local irreducible] prepare deposit post

theorem enter_dual (h : Ready g z v r) (a : Piece.Valid z.site g.size p)
    (c : z.okay p.time) (x : Tickets) (y : Batch) :
    ∃ z' x' y' d, enter (z.state v r x y,g.size,g.threshold,p) =
      (Rack.state z' v r x' y',d) ∧
      Ready g z' v r ∧ Admits g p z x y z' x' y' ∧
      d+due g z' x' y' ≤ due g z x y+tariff g z.site ∧
      x'.size+tokensDue g z' ≤ x.size+tokensDue g z+700000 := by
  obtain ⟨f,k⟩ := token_spec z.site.board p
  obtain ⟨t,u,l,d,e,w,h',c',a',b⟩ := prepare_spec h c (a.tidy h.valid.graphic) x y
  have q := w.valid.mpr a
  rw [← w.board] at a'
  obtain ⟨m,d',E,f',j,s,q'⟩ := post_spec h' q c'.1 u l
  obtain ⟨o,y',d'',j',n,z₀,q''⟩ :=
    deposit_spec (f:=ownerSet t p) h' q rfl a' u m
  refine ⟨_,_,_,(token (z.site.board,p)).2+(d+(d'+d''+1)+1)+1,?_,n,
    .add _ E w c' j (s.join z₀ (by simp [mute])),?_,?_⟩
  · simp only [Piece.time] at e
    simp only [enter,Cost.bind,Cost.frame,Rack.state,Rack.vault,Session.pad,f] at e f' j' ⊢
    simp only [e,f',j']
  · unfold due at b q'' ⊢
    unfold tariff
    unfold toll at q'
    rw [w.height] at q'
    rw [w.price] at q''
    omega
  have n₀ := (w.tokens ⟨h.width,h.storage⟩).2
  have n₁ := deposit_due q'' z₀
  omega

end GMP.Search.Depot

/-!
# Separate accounting at one visited registry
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
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

attribute [local irreducible] touch enter

theorem Good.visit_dual {M : Directory} (h : Good a i b) (g : a.Valid)
    (m : M[i]? = some b.z.pocket)
    (p : Flight.legal a.N u.2) (clk : b.z.okay u.time) (x : Tickets) (y : Batch) :
    ∃ b' x' y' d, touch (a.key i (a.signal i u),a.scene M x y) =
      (a.scene (M.setIfInBounds i b'.z.pocket) x' y',d) ∧
      Admission a i u b x y b' x' y' ∧
      d+due a.g b'.z x' y' ≤ due a.g b.z x y+a.amount ∧
      x'.size+tokensDue a.g b'.z ≤ x.size+tokensDue a.g b.z+700000 := by
  obtain ⟨z,t,w,d,e,h',v,r,pay⟩ := enter_dual h.ready (h.signal g p) clk x y
  obtain ⟨q,hist,f,clock⟩ := v.timeline h.wired.good.tiling.proper
  obtain ⟨E,L,O⟩ := v.wired h.wired h'
  have art : Good a i ⟨z,E⟩ :=
    ⟨h',L,v.small h.small h',q.board.trans h.board,q.film.trans h.film,q.height.trans h.height,v.ranked h.ranked, v.counted h.counted⟩
  refine ⟨⟨z,E⟩,t,w,d+49,touch_eq h m art.board art.film e,
    ⟨art,q,hist,f,clock,v.written h',O⟩,?_,pay⟩
  change d+49+due _ z _ _ ≤ _
  rw [← h.tariff]
  omega

end GMP.Search.City

/-!
# Local ticket reserve across a complete route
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
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

def ticketReserve (a : Station) (Z : State) :=
  ∑ i ∈ Finset.range (a.K+1), Depot.tokensDue a.g (Z.office i).z

theorem reserve_install (r : i ≤ a.K) (Z : State) (b : Office) :
    ticketReserve a (Z.install i b) + Depot.tokensDue a.g (Z.office i).z =
      ticketReserve a Z + Depot.tokensDue a.g b.z := by
  have h : i ∈ Finset.range (a.K+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le r)
  unfold ticketReserve
  rw [← Finset.sum_erase_add _ _ h,← Finset.sum_erase_add (Finset.range _) (fun j =>
    Depot.tokensDue a.g (Z.office j).z) h,State.install_here]
  have e := Finset.sum_congr (s₁:=(Finset.range (a.K+1)).erase i) rfl
    (f:=fun j => Depot.tokensDue a.g ((Z.install i b).office j).z)
    (g:=fun j => Depot.tokensDue a.g (Z.office j).z)
    (fun j hj => by rw [State.install_other _ _ (Finset.mem_erase.mp hj).1])
  rw [e]
  omega

attribute [local irreducible] touch record

theorem apply_dual (g : a.Valid) (h : Flight.legal a.N u.2)
    (q : Script a u T) (w : Align T p n)
    (m : Stable a Z) (s : Rolling u Z p) (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, Each.applyAll record p (a.stage u Z x y) =
      (a.stage u Z' x' y',d) ∧ Stable a Z' ∧
      Transition a u Z x y Z' x' y' ∧ Advanced u a p Z Z' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+p.length*(a.amount+2) ∧
      ticketReserve a Z' + x'.size ≤ ticketReserve a Z+x.size+p.length*700000 := by
  induction p generalizing Z x y n with
  | nil =>
    exact ⟨Z,x,y,0,rfl,m,m.skip _ _ _,⟨fun _ e => (names_nil e).elim,fun _ _ => rfl⟩,
      by simp,by simp⟩
  | cons r p ih =>
    by_cases e : r.2.1 = true
    · have i := g.bound (Flight.seen (i:=r.1) ⟨r,w.head,rfl,e⟩ q)
      have k := s r.1 (names_cons.mpr (.inl ⟨rfl,e⟩))
      obtain ⟨b,X,Y,D,j,v,f,o⟩ := (m.good _ i).visit_dual g (m.data _ i) h k x y
      have un := w.unique g q e
      obtain ⟨B,C,E,F,j',m',t',r',z,z'⟩ := ih w.tail (m.install i v.good) (s.next un b) X Y
      refine ⟨B,C,E,D+1+F+1,?_,m',(v.transition m i).join t',r'.next e un v,?_,?_⟩
      · simp only [Each.applyAll,Cost.bind,record_enabled (b:=b) q w e j,j']
      · have := step_bill i b f
        rw [List.length_cons,Nat.add_mul,one_mul]
        omega
      have := reserve_install i Z b
      rw [List.length_cons,Nat.add_mul,one_mul]
      omega
    obtain ⟨B,C,E,F,j',m',t',r',z,z'⟩ := ih w.tail m s.tail x y
    refine ⟨B,C,E,1+F+1,?_,m',t',r'.skip e,?_,?_⟩
    · simp only [Each.applyAll,Cost.bind,record_kept e,j']
    · rw [List.length_cons,Nat.add_mul,one_mul]
      omega
    exact z'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)

end GMP.Search.City

/-!
# Simultaneous scalar and ticket bounds for the charged route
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
  {y y' : Batch} {α β : Pin} {l : List Ticket}

variable {Z Z' Z'' : State} {x'' : Tickets} {y'' : Batch}

variable {r : Flight.Row} {p : List Flight.Row} {T : Array Flight.Row}

variable {lives : Signal → Prop} {γ : Pin}

attribute [local irreducible] record

theorem distribute_dual (g : a.Valid) (h : Flight.legal a.N u.2)
    (q : Script a u T) (m : Stable a Z) (e : Dated a Z u.time)
    (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, distribute (T,a.stage u Z x y) =
      ((T,a.stage u Z' x' y'),d) ∧ Entry a u Z x y Z' x' y' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+4+4*a.steps*(a.amount+5) ∧
      ticketReserve a Z' + x'.size ≤ ticketReserve a Z+x.size+4*a.steps*700000 := by
  have n : Align T T.toList 0 := by simp [Align]
  obtain ⟨B,C,D,F,v,r,t,w,b,b'⟩ := apply_dual g h q n m (e.rolling g h q) x y
  refine ⟨B,C,D,F+4+3*T.size,?_,e.enter g h q r t w,?_,?_⟩
  · rw [distribute,Each.run_eq,v]
  have len : T.size = 4*a.steps := q.1
  rw [Array.length_toList,len] at b
  · rw [len,show a.amount+5=(a.amount+2)+3 by omega,Nat.mul_add]
    omega
  rw [Array.length_toList,show T.size = 4*a.steps from q.1] at b'
  exact b'

attribute [local irreducible] distribute Flight.itinerary

theorem arrive_dual (g : a.Valid) (h : Flight.legal a.N u.2) (m : Stable a Z)
    (e : Dated a Z u.time) (x : Tickets) (y : Batch) :
    ∃ Z' x' y' d, arrive (a.request u Z x y) =
      (a.scene Z'.store x' y',d) ∧ Entry a u Z x y Z' x' y' ∧
      d+bill a Z' x' y' ≤ bill a Z x y+a.price ∧
      ticketReserve a Z' + x'.size ≤ ticketReserve a Z+x.size+4*a.steps*700000 := by
  obtain ⟨b,q,w⟩ := Flight.itinerary_spec g.layout.toLayout g.incident h a.stride a.steps
    (Nat.succ_pos _)
  obtain ⟨P,Q,R,V,t,z,v,l⟩ := distribute_dual g h q m e x y
  let d := (Flight.itinerary (4*a.steps,((a.N,a.K,a.stride,a.steps),u.2),a.board,a.K)).2
  refine ⟨P,Q,R,1+(d+(V+0+1)+1)+1,?_,z,?_,l⟩
  · simp only [arrive,Station.request,Station.settings,Station.stage,Station.scene,
      Station.work,Station.assets,Cost.bind,Cost.frame,Cost.mul,b,ret] at t ⊢
    rw [t]
  unfold Station.price
  unfold d
  omega

theorem Empty.ticketReserve_zero (h : Empty a Z y) : ticketReserve a Z = 0 := by
  suffices b : ticketReserve a Z ≤ 10*reserves a Z by rw [h.reserve] at b; exact Nat.eq_zero_of_le_zero b
  unfold ticketReserve reserves
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Nat.mul_le_mul_left
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

end GMP.Search.City

