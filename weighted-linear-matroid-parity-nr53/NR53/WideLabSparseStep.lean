import NR53.WideLabSparseMap

/-! D.3. Every changed row is supported on the axis set of its own cut. The identity part off that set costs no arithmetic. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew Substitute Substitute.Pool
variable {F : Type} [Field F] {n m i j k : ℕ}
  {a b : Fin n} {L S : Set (Fin n)} {p s : Fin n → ℤ}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)} {A : Form F (Fin n → F)}
  {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {v z : Mem F} {l : ℤ} {P : Recover.Tagged F (Fin n) (Fin m)}
namespace SparseMap
variable {y : SparseMap F}

theorem sparse_sum {a : Ids} (t : NR53.Names a (fun i : ↥S => i.val.val)) (u : Fin n → F) (r : ∀ i ∉ S, u i = 0)
    (f : ℕ → F) (eqn : ∀ b ∈ S, f b.val = u b) :
    (∑ k : Fin a.1, f (a.2 k.val)) = ∑ i, u i := by
  classical
  obtain ⟨e,t⟩ := t
  let g := fun k : Fin a.1 => (e k).val
  have i : Function.Injective g := fun _ _ z => e.injective (Subtype.ext z)
  have h₀ : ∀ k : Fin a.1, f (a.2 k.val) = u (g k) := by
    intro k;exact (congrArg f (t k).symm).trans (eqn _ (e k).property)
  simp_rw [h₀]
  rw [← Finset.sum_image i.injOn]
  refine (sum_subset (subset_univ _) ?_)
  intro x _ m
  apply r x
  intro d
  obtain ⟨k,v⟩ := e.surjective ⟨x,d⟩
  exact m (mem_image.mpr ⟨k,mem_univ _,congrArg Subtype.val v⟩)

theorem moved_other (y : SparseMap F) (v : Mem F) (r : ∀ j < k, y.addr j ≠ i) :
    y.moved v k i = v i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [moved,scan,loadStep,store_other _ _ (Ne.symm (r _ (by omega)))]
    exact ih (fun j e => r j (by omega))

theorem Represents.addr_unique (h : Represents y L S p M)
    (d : k < y.N) (t : j < y.N) (m : y.addr k = y.addr j) : k = j := by
  obtain ⟨e,r⟩ := h.cells
  have g : e ⟨k,d⟩ = e ⟨j,t⟩ :=
    Subtype.ext (Fin.ext ((r ⟨k,d⟩).trans (m.trans (r ⟨j,t⟩).symm)))
  exact congrArg Fin.val (e.injective g)

/-! D.3. The paid correction sum equals the full pulled-back test, including the identity rows omitted from storage. -/
namespace Represents
variable (h : Represents y L S p M)

include h

theorem at_key (d : k < y.width) : ∃ a ∈ S, a.val = y.key k := by
  obtain ⟨a,t⟩ := h.names.get k d
  exact ⟨_,a.property,t⟩

theorem unique (d : k < y.width) (t : j < y.width) (m : y.key k = y.key j) : k = j := by
  obtain ⟨e,r⟩ := h.names
  have g : e ⟨k,d⟩ = e ⟨j,t⟩ :=
    Subtype.ext (Fin.ext ((r ⟨k,d⟩).trans (m.trans (r ⟨j,t⟩).symm)))
  exact congrArg Fin.val (e.injective g)

theorem entry_eq {a : Fin n} (t : a ∈ L) (e : b ∈ S) :
    y.entry a.val b.val = level M p p (axis F a) b := by
  rw [entry,h.price _ (h.subset e),h.price _ t,h.read b e a t,level_apply]

theorem strict_off (a : Fin n) (e : b ∉ S) :
    level M p p (axis F a) b = axis F a b := by
  rw [level_apply,h.fixed b e]
  by_cases g : b = a
  · subst b;simp
  simp [axis,g]

theorem moved_at (v : Mem F) (t : k ≤ y.N) (l : i < k) :
    y.moved v k (y.addr i) = y.loaded v (y.addr i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [moved,scan,loadStep]
    by_cases q : i = k
    · subst i;rw [store_same]
    rw [store_other _ _ (show y.addr i ≠ y.addr k from
      fun u => q (h.addr_unique (by omega) (by omega) u))]
    exact ih (by omega) (by omega)

theorem stable (e : a ∉ L) (b : Fin n) :
    level M p p (axis F a) b = axis F a b := by
  rw [level_apply,h.local_map a e]
  by_cases g : b = a
  · subst b;simp
  simp [axis,g]

theorem back_eq (z : Mem F) :
    atN n (y.back z) = incoming M p (atN n z) := by
  ext i
  change y.back z i.val = _
  rw [back]
  by_cases b : i ∈ L
  case neg =>
    rw [moved_other]
    · have q : level M p p (axis F i) = axis F i := funext (h.stable b)
      rw [incoming,q]
      simp [axis,atN]
    intro j d e
    obtain ⟨a,t⟩ := h.cells.get j d
    exact b (Fin.ext (t.trans e) ▸ a.property)
  let v := level M p p (axis F i)
  have q : (∑ k : Fin y.width, y.correction z i.val k.val) =
      atN n z ⬝ᵥ (v - axis F i) := by
    refine sparse_sum h.names (fun j => z j.val * (v j - axis F i j))
      (fun j k => by simp [v,h.strict_off i k])
      (fun j => z j * (y.entry i.val j - (if j=i.val then 1 else 0))) ?_
    intro a e
    rw [h.entry_eq b e]
    simp [v,axis,Pi.single_apply,Fin.ext_iff]
  obtain ⟨k,t,u⟩ := h.cells.member ⟨i,b⟩
  have e : y.addr k = i.val := u
  rw [← e,h.moved_at z le_rfl t,e,loaded,q,dotProduct_sub]
  simp only [incoming,v,axis,dotProduct_single,mul_one,atN]
  ring

end Represents

/-! D.3. A simultaneous forward pass reads from the input vector and changes each listed coordinate once. -/
section

theorem run_other (y : SparseMap F) (v : Mem F) (r : ∀ j < k, y.key j ≠ i) :
    y.run v k i = v i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run,scan,step,store_other _ _ (Ne.symm (r _ (by omega)))]
    exact ih (fun j e => r j (by omega))

namespace Represents
variable (h : Represents y L S p M)
include h

theorem run_at (v : Mem F) (t : k ≤ y.width) (l : i < k) :
    y.run v k (y.key i) = ∑ j : Fin y.N, y.entry (y.addr j.val) (y.key i) * v (y.addr j.val) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [run,scan,step]
    by_cases q : i = k
    · subst i;rw [store_same]
    rw [store_other _ _ (show y.key i ≠ y.key k from
      fun u => q (h.unique (by omega) (by omega) u))]
    exact ih (by omega) (by omega)

theorem forward_eq (v : Mem F) :
    atN n (y.forward v) = level M p p (atN n v) := by
  ext a
  conv_rhs => rw [decompose (atN n v),map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  change y.forward v a.val = _
  rw [forward]
  by_cases e : a ∈ S
  · obtain ⟨k,t,u⟩ := h.names.member ⟨a,e⟩
    have q : y.key k = a.val := u
    rw [← q,h.run_at v le_rfl t,q]
    refine sparse_sum h.cells (fun b => atN n v b * level M p p (axis F b) a) ?_
      (fun j => y.entry j a.val * v j) ?_
    · intro b k
      have u : a ≠ b := fun t => k (t ▸ h.subset e)
      rw [h.stable k]
      simp [axis,u]
    intro b k
    rw [h.entry_eq k e,mul_comm]
    rfl
  rw [run_other]
  · simp_rw [h.strict_off _ e]
    simp [atN,axis,Pi.single_apply]
  intro j z u
  obtain ⟨b,t,w⟩ := h.at_key z
  exact e (Fin.ext (w.trans u) ▸ t)

end Represents

end

/-! D.3. Scalar scans for the two contractions of the saved equal-price block. -/
section
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ}

section
variable {d : X → SparseMap F} {u t : X → ℕ}

theorem fixed_entry (a : Fixed F d) (b : Fixed F u) (e : Fixed F t) :
    Fixed F (fun i => (d i).entry (u i) (t i)) :=
  ((a.fst.snd.get e).sameInt (a.fst.snd.get b)).by_test
    ((a.snd.snd.get e).get b) (.lit 0)

theorem fixed_key (a : Fixed F d) (b : Fixed F u) :
    Fixed F (fun i => (d i).key (u i)) :=
  a.snd.fst.snd.get b

theorem paid_sum {f : X × ℕ → F}
    (d : Fixed F t) (h : Fixed F f) (a : J → X) (u : Budget T)
    (b : ∀ i, ((t (a i)):ℝ) ≤ T i) :
    Paid F a (fun i => ∑ j : Fin (t (a i)), f (a i,j.val)) T := by
  have w := Fixed.var (F:=F) (X:=(X × ℕ) × F)
  apply (d.payScan (.lit 0) (w.snd.add (w.fst.seq h)) a u b).congr
  intro i
  rw [Fin.sum_univ_eq_sum_range (fun k => f (a i,k))]
  induction t (a i) with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,sum_range_succ]

theorem fixed_correction :
    Fixed F (fun a : ((SparseMap F × Mem F) × ℕ) × ℕ =>
      a.1.1.1.correction a.1.1.2 a.1.2 a.2) := by
  have r := Fixed.var (F:=F) (X:=((SparseMap F × Mem F) × ℕ) × ℕ)
  have k := fixed_key r.fst.fst.fst r.snd
  exact (r.fst.fst.snd.get k).mul ((fixed_entry r.fst.fst.fst r.fst.snd k).sub
    ((k.eq r.fst.snd).by_test (.lit 1) (.lit 0)))

end

/-! D.3. The same linear budget, the local axis count times the number of exceptional rows plus one, pays for either contraction. -/
section

theorem one (y : SparseMap F) : 1 ≤ y.charge :=
  one_le_mul_of_one_le_of_one_le (by simp) (by simp)

variable (d : J → SparseMap F) (v : J → Mem F)

theorem fixed_addr {f : X → SparseMap F} {g : X → ℕ} (a : Fixed F f) (b : Fixed F g) :
    Fixed F (fun i => (f i).addr (g i)) :=
  a.fst.fst.snd.get b

theorem paid_back :
    Paid F (fun i => (d i,v i)) (fun i => (d i).back (v i)) (fun i => (d i).charge) := by
  let u := fun i => ((d i).width:ℝ)+1
  have q : Budget u := by intro i;simp [u]
  let x := fun i => (d i,v i)
  have h : Budget (fun i => (d i).charge) := fun i => one _
  refine Paid.loop (n:=fun i => (d i).N) (s:=fun i => (d i).moved (v i)) h q 1 ?_
    Paid.input.fst.fst.fst.fst Paid.input.snd ?_
  · intro i;unfold u charge;push_cast; nlinarith
  let a := fun j : Tick (fun i => (d i).N) => (x j.1,j.2.val)
  have b : Budget (fun j : Tick (fun i => (d i).N) => u j.1) := fun j => q j.1
  have y := Fixed.var (F:=F) (X:=(SparseMap F × Mem F) × ℕ)
  have k := fixed_addr y.fst.fst y.snd
  have e := (y.fst.pair k).paid a b
  have l := e.seq (((y.fst.snd.get y.snd).paid _ b).pair
    (paid_sum y.fst.fst.snd.fst.fst fixed_correction _ b
      (fun _ => le_add_of_nonneg_right zero_le_one)))
  let arg := fun j => (a j,(d j.1).moved (v j.1) j.2.val)
  have r := Paid.input (F:=F) (a:=arg) (T:=fun j => u j.1)
  exact (r.snd.pair (r.fst.seq ((k.paid a b).pair l))).thenFixed
    (Fixed.left.put Fixed.right.fst (Fixed.right.snd.fst.add Fixed.right.snd.snd)) b

theorem fixed_term :
    Fixed F (fun a : ((SparseMap F × Mem F) × ℕ) × ℕ =>
      a.1.1.1.entry (a.1.1.1.addr a.2) (a.1.1.1.key a.1.2) * a.1.1.2 (a.1.1.1.addr a.2)) := by
  have r := Fixed.var (F:=F) (X:=((SparseMap F × Mem F) × ℕ) × ℕ)
  have a := fixed_addr r.fst.fst.fst r.snd
  exact (fixed_entry r.fst.fst.fst a (fixed_key r.fst.fst.fst r.fst.snd)).mul
    (r.fst.fst.snd.get a)

end

/-! D.3. Each output coordinate update is a scalar scan followed by one write. -/
theorem paid_forward (d : J → SparseMap F) (v : J → Mem F) :
    Paid F (fun i => (d i,v i)) (fun i => (d i).forward (v i)) (fun i => (d i).charge) := by
  let u := fun i => ((d i).N:ℝ)+1
  have q : Budget u := by intro i;simp [u]
  let x := fun i => (d i,v i)
  have h : Budget (fun i => (d i).charge) := fun i => one _
  refine Paid.loop (n:=fun i => (d i).width) (s:=fun i => (d i).run (v i)) h q 1 ?_
    Paid.input.fst.snd.fst.fst Paid.input.snd ?_
  · intro i;unfold u charge;push_cast;nlinarith
  let a := fun j : Tick (fun i => (d i).width) => (x j.1,j.2.val)
  have b : Budget (fun j : Tick (fun i => (d i).width) => u j.1) := fun j => q j.1
  have y := Fixed.var (F:=F) (X:=(SparseMap F × Mem F) × ℕ)
  have t := paid_sum y.fst.fst.fst.fst.fst fixed_term a b
    (fun _ => le_add_of_nonneg_right zero_le_one)
  have z := (fixed_key y.fst.fst y.snd).paid a b
  let arg := fun j => (a j,(d j.1).run (v j.1) j.2.val)
  have r := Paid.input (F:=F) (a:=arg) (T:=fun j => u j.1)
  exact (r.snd.pair (r.fst.seq (z.pair t))).thenFixed
    (Fixed.left.put Fixed.right.fst Fixed.right.snd) b

end

end SparseMap

end NR53.Wedge.Spin.Deferred
