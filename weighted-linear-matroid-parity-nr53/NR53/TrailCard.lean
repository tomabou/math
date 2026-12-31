import NR53.TrailKey
import NR53.TrailRoot

/-! Begin reconstruction with an empty registry. Sites with no saved plate coincide with original pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Skew Skew.Hubs Front Wedge Classical Packing

section
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s r w : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k l : Fin n}
  {L G : Set (Fin n)} {a b root : Fin n → Fin n}
  {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {d : Plate F n} {P : FamilyOut F (Fin n)} {t : ℕ}
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}

section
variable {g : E → Key n} {e f : E} {x y : V}
open PlateUse

def Compiled (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n) (γ : Fin n → Bool)
    (s p : Fin n → ℤ) (h : Fin n → Pile F) (a : Fin n → Fin n)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  ∃ (E V : Type) (_ : Fintype E) (_ : Fintype V) (_ : DecidableEq V)
    (T : Board F (Fin n) E V) (D : Trail V) (g : E → Key n)
    (M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F),
    Registry γ h a T D g ∧ Evolution F γ root s h a p T D g ∧
      T.Sound D s (startPrices h a p) root a p M ∧ M B = A

theorem Compiled.base (r : parts γ h a) (q : Reader.Binary root) (m : Settlement A root s p h a B u)
    (zero : ∀ i, (h i).2.1 = 0) : Compiled A root γ s p h a B := by
  obtain ⟨t,y⟩ := m.view.base_eq zero m.clean
  have price : startPrices h a p = p :=
    funext fun i => original_base (m.valid _) (zero i) i _ _
  refine ⟨Empty,Fin n,inferInstance,inferInstance,inferInstance,Board.initial F s p,
    Trail.blank (Fin n),Empty.elim,id,?_,.base zero y,?_,t.symm⟩
  · have small (k : Fin n) (f : a k = k) : ¬ IndexStack.wide k (fiber a k) := by
      rintro ⟨i,l,v,w,g,p,t⟩
      exact t (q i k l (y _ _ ((show a i = k from v).trans f.symm))
        (y _ _ ((show a l = k from w).trans f.symm)) g p)
    refine ⟨fun e => Empty.elim e,fun e => Empty.elim e,?_,fun e => Empty.elim e,fun k f w => (small k f w).elim⟩
    rintro z ⟨L,l,v,_⟩
    have fixed := m.view.fixed z.2
    exact (small _ fixed (lift_wide v (l.hit (r _ fixed)).1 l.sub _)).elim
  rw [price]
  exact (Board.start_sound s p root).coarsen m.view.covers

/-! Reassemble a saved plate. Each case returns its own matrix, exact model, unique address assignment and erased construction trace. -/
theorem Compiled.step (r : parts γ h a) (f : Matches γ s root) (m : Settlement A root s p h a B u)
    (z : Branch s p h a j d P t)
    (b : Compiled A root γ s (earlier a j d p) (previous a j d h) (pin a j d)
      (PlateUse.prior a j d B)) :
    Compiled A root γ s p h a B := by
  obtain ⟨E,V,_,_,_,T,D,g,M,R,Y,S,y⟩ := b
  have o := opening m.view.fixed z
  have data : Frame γ root s p h a j d P t T D g :=
    ⟨z,m.view.fixed,r,R,_,_,S⟩
  rw [z.unchanged] at S
  have H := S.coarsen (b:=a) (fun i k t => (o.parent _).symm.trans
    ((congrArg a t).trans (o.parent k)))
  have U := H.localize z.charged (Branch.inside (a:=a) (j:=j) (d:=d))
  have G := R.install (PlateUse.block a j d)
  have q := z.shears (m.sign _)
  have cy : scalar a j d j = 0 := by simp [PlateUse.scalar,replacePart,z.fixed,z.info.pinned]
  by_cases w : IndexStack.wide j (fiber a j)
  · by_cases e : marked γ (previous a j d h) (pin a j d) (token γ a j)
    · obtain ⟨l,m,v⟩ := pivot_ready o r R H f e
      have v' : (placed T a j d).Reusable D a j l := ⟨v.top,v.central,v.sites⟩
      have b := U.reuse v' q cy t
      rw [z.recover] at b
      exact ⟨E,V,inferInstance,inferInstance,inferInstance,_,_,g,_,register_reuse o r G U _ t m v',.again data Y m v,b,y⟩
    have b := U.mount q t
    rw [z.recover] at b
    exact ⟨Option E,Extended V,inferInstance,inferInstance,inferInstance,_,_,_,_,register_new o r G U _ t w e,.fresh data Y w e,b,y⟩
  have v := simple_node o r R H f w (m.sign _)
  have v' : (placed T a j d).SimplePart root a s j :=
    ⟨v.pure,v.mates,v.two,v.same,v.signed⟩
  have b := U.reset v' q cy t
  rw [z.recover] at b
  exact ⟨E,V,inferInstance,inferInstance,inferInstance,_,D,g,_,register_reset o r G t w,.reset data Y w v,b,y⟩

end

/-! Complete compression by well-founded descent on the number of saved frames. The count of installed pairs only depends on distinct keys. -/
section
variable {g : E → Key n} {e f : E}

theorem compile {p : Fin n → ℤ} {h : Fin n → Pile F} {a : Fin n → Fin n}
    {B : Matrix (Fin n) (Fin n) F} {u : Fin n → Fin n → F}
    (r : parts γ h a) (q : Reader.Binary root) (f : Matches γ s root)
    (m : Settlement A root s p h a B u) :
    Compiled A root γ s p h a B := by
  by_cases empty : ∀ i, (h i).2.1 = 0
  · exact .base r q m empty
  obtain ⟨i,ne⟩ := not_forall.mp empty
  obtain ⟨d,P,t,z⟩ := m.find ne
  obtain ⟨v,b⟩ := m.prior z
  exact Compiled.step r f m z (compile ((opening m.view.fixed z).back r) q f b)
termination_by mass h
decreasing_by exact z.less

variable {x : Cabinet F}

theorem Registry.bound (r : Registry (side (small n x.1.1.1.1.1.2))
    (piles n x) (currentPin n x) T D g) (z : upper n x) :
    Fintype.card E ≤ 4*x.1.1.1.1.1.2+2 := by
  obtain ⟨b,l,w⟩ := z
  have y : univ.image g ⊆ b := by
    intro c t
    obtain ⟨e,_,rfl⟩ := mem_image.mp t
    obtain ⟨L,t,u,m⟩ := r.valid e
    have p := w (g e).2 L _ t u
    rwa [show (rows _ L,(g e).2) = g e from Prod.ext m.symm rfl] at p
  have v := card_le_card y
  rw [card_image_of_injective _ r.unique,card_univ] at v
  exact v.trans l

end

end

/-! The real coordinate labeling gives exactly the two mates at every ordinary leaf and agrees with the recorded row side. -/
section
variable {F : Type} [Field F] {n : ℕ}
  {s : Fin n → ℤ} {root : Fin n → Fin n} {A : Matrix (Fin n) (Fin n) F}
variable {m l : ℕ} {Y : Mat F m l} {w : Fin l → ℤ} {J : Selection l}
  {f : Fin l × Bool ≃ Fin n} {z : Cabinet F}

theorem different (r : Represents Y J f root A s) (b : Reader.Binary root)
    (i k : Fin l × Bool) (e : root (f i) = root (f k)) : i.1 = k.1 := by
  by_cases q : f i = f k
  · exact congrArg Prod.fst (f.injective q)
  have z : f (k.1,!k.2) ≠ f k := f.injective.ne (by cases k with
    | mk j y => cases y <;> simp)
  have t := f.injective (b _ _ _ e (r.paired (k.1,!k.2) k rfl) q z)
  rw [t]

theorem matching (r : Represents Y J f root A s) (b : Reader.Binary root)
    (u : Front.paint n z.1.1 = s) : Matches (Level.row z n) s root := by
  constructor
  · intro i
    rw [← u,Front.paint,Level.row]
    cases side (small n z.1.1.1.1.1.2) i <;> simp
  · intro i
    obtain ⟨⟨i,y⟩,rfl⟩ := f.surjective i
    exact ⟨f (i,!y),f.injective.ne (by cases y <;> simp),r.paired _ _ rfl⟩
  intro i k e
  obtain ⟨i,rfl⟩ := f.surjective i
  obtain ⟨k,rfl⟩ := f.surjective k
  rw [r.side,r.side,basisSide,basisSide,different r b i k e]

theorem Ordered.parts (o : Ordered n z) :
    Bands.parts (Level.row z n) (piles n z) (currentPin n z) := by
  intro i m
  have y := o i
  rw [m] at y
  exact y

/-! The terminal certificate uses at most four times the row count plus three pairs, including the final parity adjustment. -/
def Report (z : Cabinet F) (Y : Mat F m l) (J : Selection l)
    (w : Fin l → ℤ) (f : Fin l × Bool ≃ Fin n) : Prop :=
  ∃ (E V : Type) (_ : Fintype E) (_ : Fintype V) (_ : DecidableEq V)
    (T : Board F (Fin n) E V) (D : Trail V) (g : E → Key n) (root : Fin n → Fin n)
    (M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F),
    Registry (Level.row z n) (piles n z) (currentPin n z) T D g ∧
    Evolution F (Level.row z n) root (Front.paint n z.1.1) (piles n z) (currentPin n z)
      (evalAt n z.1.1.1.2) T D g ∧
    T.Sound D (Front.paint n z.1.1) (leafPrice n z) root (currentPin n z) (evalAt n z.1.1.1.2) M ∧
    Matches (Level.row z n) (Front.paint n z.1.1) root ∧
    Fintype.card E ≤ 4*Level.count z+2 ∧
    (∀ (h : ℕ) (d : Fin h ≃ Option E),
      ((T.finish (evalAt n z.1.1.1.2) (entries n z)).read f d).Interior
        (D.extend (T.dark (evalAt n z.1.1.1.2)) 1) Y J w)

/-! End-to-end realization from a recorded walk with the pivot inheritance invariant. All labels, contacts and prices come from the same final cabinet. -/
section
open Reprice
variable {K : Type} {τ : Task K n} {S : Finset K}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} [DecidableEq F]

theorem report (t : History τ A s z S) (q : Stacked R z P) (o : Ordered n z)
    (r : Represents Y J f (Recording.label τ) A s)
    (fee : ∀ i, leafPrice n z (f (i,false)) + leafPrice n z (f (i,true)) =
      if i ∈ J then -(2*w i) else 2*w i) :
    Report z Y J w f := by
  obtain ⟨u,b⟩ := t.closed q
  have l : Board.Legal s (evalAt n z.1.1.1.2) D.B := by
    refine ⟨D.form,fun i k y => ?_⟩
    rw [← t.paint]
    exact (q.root.priced i).lower k (by rwa [matrix_at])
  have co (i k : Fin n) (e : Wedge.home R i = Wedge.home R k) :
      evalAt n z.1.1.1.2 i % 2 = evalAt n z.1.1.1.2 k % 2 := by
    have x := q.root.same i
    have y := q.root.same k
    rw [show R.hub (R.ofAxis i) = R.hub (R.ofAxis k) from e] at x
    have w := congrArg Fin.val (x.symm.trans y)
    simp only [tint] at w
    unfold evalAt
    omega
  obtain ⟨pin,me⟩ := printed (z:=z) q.root.data
  have v := o.parts
  rw [pin] at v
  have bi := Reader.binary τ
  obtain ⟨E,V,_,_,_,T,B,g,M,L,G,c,d⟩ :=
    compile v bi (matching r bi t.paint) b
  let initial := startPrices (piles n z) (Wedge.home R) (evalAt n z.1.1.1.2)
  have h : AtRoot Y J w f s initial (evalAt n z.1.1.1.2) (Recording.label τ)
      (Wedge.home R) M D.B := by
    refine ⟨l,co,r.side,r.paired,?_,fun K => by rw [d]; exact r.bases K⟩
    simpa only [leafPrice,(printed q.root.data).1] using fee
  refine ⟨E,V,inferInstance,inferInstance,inferInstance,T,B,g,Recording.label τ,M,?_⟩
  have y := L
  rw [← pin] at y
  have bound := y.bound (o.bounded q.root.data)
  rw [t.paint,leafPrice,pin,me]
  exact ⟨L,G,c,matching r bi t.paint,bound,fun _ a => h.interior (different r bi) c a⟩

end

/-! With no outstanding singleton, exactly the coordinates of selected pairs are on the row side. -/
theorem report_rows (r : Represents Y J f root A s) (u : Front.paint n z.1.1 = s)
    (b : Level.count z ≤ n) : Level.count z = m := by
  have eq : (J ×ˢ (univ : Finset Bool)).image f = small n (Level.count z) := by
    ext i
    obtain ⟨⟨i,b⟩,rfl⟩ := f.surjective i
    have p : f (i,b) ∈ (J ×ˢ (univ : Finset Bool)).image f ↔ i ∈ J := by
      simp [mem_image]
    rw [p]
    have e := r.side (i,b)
    rw [← u,Front.paint,basisSide] at e
    change i ∈ J ↔ f (i,b) ∈ small n z.1.1.1.1.1.2
    simp only [side,decide_eq_true_eq] at e
    split_ifs at e <;> simp_all
  have t := congrArg Finset.card eq
  rw [card_image_of_injective _ f.injective,card_product,card_univ,Fintype.card_bool,
    small_card b,mul_comm,r.basis.2] at t
  exact t.symm

end

end NR53.Phys.Bands
