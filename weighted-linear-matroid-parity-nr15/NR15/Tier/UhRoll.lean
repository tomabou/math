import NR15.Tier.UgAscent

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Balance.Detail
open Roll Finset Front Wedge Wedge.Spin Wedge.Spin.Fold Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] {n k m e j q b : ℕ}
  {z : Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}

inductive Traced (i : Fin n) : Pile F → ℕ → List (Slip F (Fin n)) → Prop
  | nil {h : Pile F} {j : ℕ} (b : h.2.1 = 0) : Traced i h j []
  | out {h : Pile F} {j : ℕ} {x : Slip F (Fin n)} {xs : List (Slip F (Fin n))}
      (r : i ∉ x.domain) (a : Traced i h j xs) : Traced i h j (x::xs)
  | hit {h : Pile F} {j : ℕ} {x : Slip F (Fin n)} {xs : List (Slip F (Fin n))}
      (r : i ∈ x.domain) (b : 0 < h.2.1) (p : 0 < h.1)
      (w : x.width = (h.1:ℤ)) (v : delta x i = (Pile.top h).2.2.1)
      (c : j = x.center.val)
      (a : Traced i (Pile.pop h) (Pile.top h).2.1 xs) : Traced i h j (x::xs)

theorem avoids (a : Traced i h j xs) (b : h.2.1 = 0) : ∀ x ∈ xs, i ∉ x.domain := by
  induction a with
  | nil => simp
  | out r a ih => simpa using And.intro r (ih b)
  | hit _ y => omega

theorem append_left (a : ∀ x ∈ xs, i ∉ x.domain) (c : Traced i h j ys) :
    Traced i h j (xs++ys) := by
  induction xs with
  | nil => exact c
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at a
    exact .out a.1 (ih a.2)

theorem append_right (c : Traced i h j xs) (a : ∀ x ∈ ys, i ∉ x.domain) :
    Traced i h j (xs++ys) := by
  induction c with
  | nil b => simpa only [List.nil_append,List.append_nil] using append_left (ys:=[]) a (Traced.nil (i:=i) b)
  | out r _ ih => exact .out r ih
  | hit r b p w v c _ ih => exact .hit r b p w v c ih

theorem node (g : Rapid.Good n z) (a : pending z = true) :
    ∃ x : Slip F (Fin n), Note n (line z (pivot z)) x ∧
      ∀ (i : Fin n) (xs ys : List (Slip F (Fin n))),
        Traced i ((kids z).2.2 i.val) ((kids z).1.2.1 i.val) xs → Traced i ((tail z).2.2 i.val) ((tail z).1.2.1 i.val) ys →
          Traced i (z.2.2 i.val) (z.1.2.1 i.val) (ys++x::xs) := by
  obtain ⟨_,_,_,_,A,p,h,S,r,d,t,s,P,w,_⟩ := g.opened a
  refine ⟨entry z r,⟨fun _ => Iff.rfl,rfl,rfl,w.chosen,fun _ => rfl⟩,?_⟩
  intro i xs ys c l
  simp only [kids,tail,isolate,g.size,tab_in _ _ i.isLt,Bool.false_eq_true,ite_false,w.mask] at c l
  by_cases m : A i = r
  · simp only [m,ite_true] at c l
    have y := w.old i (w.here m)
    have b : 0 < (z.2.2 i.val).2.1 := y.height.symm ▸ w.points.exists_at i m
    have e : (z.2.2 i.val).1 = t := y.len.trans (w.len i m)
    refine append_left (avoids l rfl) (.hit ((w.mask i).mpr m) b (live g b) ?_ ?_ ?_ c)
    · change ((z.2.2 (pivot z)).1:ℤ) = _
      rw [w.chosen,w.length,e]
    · have v := (w.mask i).mpr m
      rw [w.chosen] at v
      simp only [delta,entry,line,column,g.size,tab_in _ _ i.isLt,v,ite_true,w.chosen,
        Fin.val_inj,add_sub_cancel_right]
    · have v := (w.mask i).mpr m
      rw [area,g.size,tab_in _ _ i.isLt] at v
      exact (of_decide_eq_true (Bool.and_eq_true_iff.mp v).2).trans w.chosen
  · simp only [m,ite_false] at c l
    exact append_right l (by
      rw [List.forall_mem_cons]
      exact ⟨fun u => m ((w.mask i).mp u),avoids c rfl⟩)

theorem trace_walk (g : Rapid.Good n z) (m : Roll.depth z < e)
    (b : t.2.1.1 = n) (w : Stack n t xs) :
    let u := (Collect.walk e z t).1
    u.2.1.1 = n ∧ ∃ ys, Stack n u (ys++xs) ∧ ∀ i : Fin n, Traced i (z.2.2 i.val) (z.1.2.1 i.val) ys := by
  induction e generalizing z t xs with
  | zero => omega
  | succ e ih =>
    cases r : pending z
    · rw [Collect.done r]
      exact ⟨b,[],w,fun i => .nil (all_empty g r i)⟩
    rw [Collect.step r]
    obtain ⟨a,c,l,h,_⟩ := g.opened r
    obtain ⟨x,v,s⟩ := node g r
    obtain ⟨p,ys,f,y⟩ := ih a (by omega) b w
    obtain ⟨d,us,o,j⟩ := ih c (by omega) (t:=push z (Collect.walk e (kids z) t).1)
      p (pushed f p v)
    refine ⟨d,us++x::ys,?_,fun i => s i ys us (y i) (j i)⟩
    rw [List.append_assoc,List.cons_append]
    exact o

theorem trace (g : Rapid.Good n z) :
    ∃ xs, Stack n (extract z) xs ∧ ∀ i : Fin n, Traced i (z.2.2 i.val) (z.1.2.1 i.val) xs := by
  obtain ⟨_,xs,w,v⟩ := trace_walk g (Nat.lt_succ_self _) (xs:=[]) (t:=start z)
    g.size ⟨rfl,trivial⟩
  rw [List.append_nil] at w
  exact ⟨xs,w,v⟩


end NR53.Phys.Reader.Collect.Balance.Detail
