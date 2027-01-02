import NR15.Tier.SrRecord

/-! The scalar part of a current pile determines the pile built
by the postorder reader. Include each suspended head in the trace. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Archive
open NR53 NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Phys.Reader.Collect.Balance Roll Finset Matrix
open NR53.Front NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Branched NR53.Branched.Reduce NR53.Repair.Actual
open scoped Classical
variable {F : Type} [Field F] {n a k m e j q b p : ℕ}
  {z : Roll.Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}

inductive Pinned (i : Fin n) : ℕ → Pile F → List (Slip F (Fin n)) → Prop
  | nil {j : ℕ} {h : Pile F} (b : h.2.1 = 0) : Pinned i j h []
  | out {j : ℕ} {h : Pile F} {x : Slip F (Fin n)} {xs : List (Slip F (Fin n))}
      (r : i ∉ x.domain) (a : Pinned i j h xs) : Pinned i j h (x::xs)
  | hit {j : ℕ} {h : Pile F} {x : Slip F (Fin n)} {xs : List (Slip F (Fin n))}
      (r : i ∈ x.domain) (b : 0 < h.2.1) (p : 0 < h.1)
      (w : x.width = (h.1:ℤ)) (v : delta x i = (Pile.top h).2.2.1)
      (l : j = x.center.val) (a : Pinned i (Pile.top h).2.1 (Pile.pop h) xs) : Pinned i j h (x::xs)

theorem pinned_avoids (a : Pinned i j h xs) (b : h.2.1 = 0) : ∀ x ∈ xs, i ∉ x.domain := by
  induction a with
  | nil => simp
  | out r a ih => simpa using And.intro r (ih b)
  | hit _ y => omega

theorem pin_left (a : ∀ x ∈ xs, i ∉ x.domain) (c : Pinned i j h ys) :
    Pinned i j h (xs++ys) := by
  induction xs with
  | nil => exact c
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at a
    exact .out a.1 (ih a.2)

theorem pin_right (c : Pinned i j h xs) (a : ∀ x ∈ ys, i ∉ x.domain) :
    Pinned i j h (xs++ys) := by
  induction c with
  | @nil j h b => simpa only [List.nil_append,List.append_nil] using pin_left (ys:=[]) a (Pinned.nil (i:=i) (j:=j) b)
  | out r _ ih => exact .out r ih
  | hit r b p w v l _ ih => exact .hit r b p w v l ih


variable [DecidableEq F]

theorem pin_node (g : Rapid.Good n z) (a : pending z = true) :
    ∃ x : Slip F (Fin n), Note n (line z (pivot z)) x ∧
      ∀ (i : Fin n) (xs ys : List (Slip F (Fin n))),
        Pinned i ((kids z).1.2.1 i.val) ((kids z).2.2 i.val) xs → Pinned i ((tail z).1.2.1 i.val) ((tail z).2.2 i.val) ys →
          Pinned i (z.1.2.1 i.val) (z.2.2 i.val) (ys++x::xs) := by
  obtain ⟨_,_,_,_,A,p,h,S,r,d,t,s,P,w,_⟩ := g.opened a
  refine ⟨entry z r,⟨fun _ => Iff.rfl,rfl,rfl,w.chosen,fun _ => rfl⟩,?_⟩
  intro i xs ys c l
  simp only [kids,tail,Collect.isolate,g.size,tab_in _ _ i.isLt,Bool.false_eq_true,ite_false,w.mask] at c l
  by_cases m : A i = r
  · simp only [m,ite_true] at c l
    have y := w.old i (w.here m)
    have b : 0 < (z.2.2 i.val).2.1 := y.height.symm ▸ w.points.exists_at i m
    have e : (z.2.2 i.val).1 = t := y.len.trans (w.len i m)
    refine pin_left (pinned_avoids l rfl) (.hit ((w.mask i).mpr m) b (live g b) ?_ ?_ ?_ c)
    · change ((z.2.2 (pivot z)).1:ℤ) = _
      rw [w.chosen,w.length,e]
    · have v := (w.mask i).mpr m
      rw [w.chosen] at v
      simp only [delta,entry,Collect.line,Collect.column,g.size,tab_in _ _ i.isLt,v,ite_true,w.chosen,
        Fin.val_inj,add_sub_cancel_right]
    · exact (w.head i (w.here m)).trans (congrArg Fin.val m)
  · simp only [m,ite_false] at c l
    exact pin_right l (by
      rw [List.forall_mem_cons]
      exact ⟨fun u => m ((w.mask i).mp u),pinned_avoids c rfl⟩)

theorem pin_walk (g : Rapid.Good n z) (m : Roll.depth z < e)
    (b : t.2.1.1 = n) (w : Stack n t xs) :
    let u := (Collect.walk e z t).1
    u.2.1.1 = n ∧ ∃ ys, Stack n u (ys++xs) ∧ ∀ i : Fin n, Pinned i (z.1.2.1 i.val) (z.2.2 i.val) ys := by
  induction e generalizing z t xs with
  | zero => omega
  | succ e ih =>
    cases r : pending z
    · rw [Collect.done r]
      exact ⟨b,[],w,fun i => .nil (all_empty g r i)⟩
    rw [Collect.step r]
    obtain ⟨a,c,l,h,_⟩ := g.opened r
    obtain ⟨x,v,s⟩ := pin_node g r
    obtain ⟨p,ys,f,y⟩ := ih a (by omega) b w
    obtain ⟨d,us,o,j⟩ := ih c (by omega) (t:=push z (Collect.walk e (kids z) t).1)
      p (pushed f p v)
    refine ⟨d,us++x::ys,?_,fun i => s i ys us (y i) (j i)⟩
    rw [List.append_assoc,List.cons_append]
    exact o

theorem pin_trace (g : Rapid.Good n z) :
    ∃ xs, Stack n (extract z) xs ∧ ∀ i : Fin n, Pinned i (z.1.2.1 i.val) (z.2.2 i.val) xs := by
  obtain ⟨_,xs,w,v⟩ := pin_walk g (Nat.lt_succ_self _) (xs:=[]) (t:=Collect.start z)
    g.size ⟨rfl,trivial⟩
  rw [List.append_nil] at w
  exact ⟨xs,w,v⟩


end NR15.Small.Screen.Archive

