import NR53.AdaptiveChange

/-! Adding zero columns to the internal multiplication leaves the full report unchanged, including every padding cell. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}

section
variable {m : ℕ} {u v : Report F} {V Z : Grid F} {f : Rule F} {old : Bool}

theorem Pad.grow {w : Mem F} (q : Pad t w) (h : t ≤ m) : Pad m w :=
  fun k v => q k (h.trans v)

theorem Good.grow (q : Good n t u) (h : t ≤ m) : Good n m u :=
  fun i c => ⟨(q i c).1.grow h,(q i c).2.grow h⟩

theorem same_many (h : t ≤ m) (g : Good n t u) (z : ∀ i < n, Pad t (Z i)) :
    applyMany n m Z u = applyMany n t Z u := by
  funext i
  by_cases v : i < n
  · rw [apply_row v ((z i v).grow h) (g.grow h),apply_row v (z i v) g]
  simp [applyMany,rectangle,tab,v]

theorem same_merge (h : t ≤ m) (p : Good n t u) (q : Good n t v) :
    merge old n m u v = merge old n t u v := by
  unfold merge
  rw [same_many (Z:=u.2.1) h q (fun _ b => (p _ b).1),
    same_many (Z:=v.2.1) h p (fun _ b => (q _ b).1),
    same_many (Z:=v.2.2) h p (fun _ b => (q _ b).2)]

theorem same_run (h : t ≤ m) (e : ∀ j z, Pad t (f j z).2)
    (v : Start old f V Z (2^d) t b) :
    run old f m d b Z = run old f t d b Z := by
  induction d generalizing b Z with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ,mul_two] at v
    have l : Start old f V Z (2^d) t b :=
      ⟨fun _ w => v.pad _ (by omega),fun _ w => v.eq _ (by omega)⟩
    have k := correct e l
    have r := start_right v k
    have y : shift old (2^d) m Z (run old f t d b Z) =
        shift old (2^d) t Z (run old f t d b Z) := by
      unfold shift
      rw [same_many (Z:=lower (2^d) Z) h k.good (fun i a => by
        rw [lower_eq a]
        exact v.pad _ (by omega))]
    rw [run,run,ih l,y,ih r]
    exact same_merge h k.good (correct e r).good

theorem initial_run (h : t ≤ m) (e : ∀ j z, Pad t (f j z).2)
    (p : ∀ i, Pad t (V i)) :
    run old f m d 0 V = run old f t d 0 V :=
  same_run (V:=V) h e ⟨fun _ _ => p _,fun _ _ => by cases old <;> simp [seq,adjust]⟩

end

/-! Charging a wide enough internal array works even when there are more operations than physical axes. -/
section
variable [DecidableEq F] {s : ℝ}

theorem extra_space (hn : 0 < n) (hs : 2 ≤ s) :
    (n:ℝ) ≤ WideChoice.tariff s n (n+t) ∧ (t:ℝ) ≤ WideChoice.tariff s n (n+t) ∧
      (n:ℝ)*t ≤ WideChoice.tariff s n (n+t) := by
  have v := WideChoice.panel hn (Nat.le_add_right n t) hs
  exact ⟨v.1,(Nat.cast_le.mpr (Nat.le_add_left _ _)).trans v.2.1,
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left _ _))
      (by positivity)) v.2.2⟩

theorem paid_more (old : Bool) (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (x : I → Packet F) (pos : ∀ i, 0 < (x i).1) (u : ∀ i, 0 < (x i).2.1.1) :
    Paid F x (fun i => solve old (x i))
      (fun i => WideChoice.tariff s (x i).1 ((x i).1+(x i).2.1.1)) := by
  let q := fun i => (x i).2.1
  let n := fun i => (x i).1
  let A : Table F Settings I := { menu F old q with t := fun i => n i + (q i).1 }
  have h : Dense F s n A.t := ⟨P,hs,pos,fun _ => Nat.le_add_right _ _⟩
  have y := Paid.input (F:=F) (a:=x) (T:=WideChoice.invoice s n A.t)
  have v := Fixed.var (F:=F) (X:=Packet F)
  have w := Fixed.var (F:=F) (X:=(Packet F × ℕ) × ℕ)
  have z := v.fst.payRect v.snd.fst.fst
    ((w.fst.fst.snd.snd.get w.fst.snd).get w.snd) x h.limit
    (fun i => extra_space (pos i) hs.le)
  have a : A.Calls := by
    have u' := paid_rule (F:=F) q u old
    unfold Table.Calls at u' ⊢
    exact u'.mono (fun i => Nat.cast_le.mpr (Nat.le_add_left _ _))
  have b := (v.fst.inc v.snd.fst.fst).paid x h.limit
  have r := (y.fst.pair (b.pair (y.snd.fst.pair z))).seq
    (Table.paid (fun i => rows (x i)) h a)
  apply r.congr
  intro i
  refine initial_run (V:=rows (x i)) (t:=2*(x i).2.1.1)
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) ?_ ?_
  · intro j z k l
    exact pad_rule old (x i).2.1 j z k (by omega)
  · intro j k l
    have h : (x i).2.1.1 ≤ k := by omega
    by_cases w : j < (x i).1 <;> simp [rows,rectangle,tab,w,Nat.not_lt.mpr h]

end

end NR53.Replace
