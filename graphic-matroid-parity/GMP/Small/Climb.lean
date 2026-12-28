import GMP.Small.Network

/-!
# Compiling one path of the weighted union forest

Only an offset of a strict parent link is added. Nonroot sizes double
along the path, paying for every read and append, including the last
root check. A gate can target either an edge slot or an output slot.
-/

namespace GMP.Small

open GMP.Cost GMP.Reduction.ArrayCode GMP.Greedy

abbrev Path := ((ℕ × ℕ × ℕ) × Array ℕ) × ℕ × Tape

def hop (_ : ℕ) (q : Path) : Run (Path × Bool) :=
  Cost.bind (Cost.read q.1.2 q.2.1 0) fun j =>
  branch (Cost.eq q.2.1 j)
    (fun _ => ret (q,true))
    (fun _ =>
      Cost.bind (add q.1.1.2.1 q.2.1) fun a =>
      Cost.bind (frame appendCell ((q.1,j),q.2.2,a,q.1.1.2.2)) fun t =>
      ret ((t.1.1,t.1.2,t.2),false))

def emit (q : Path) := repeatUntil q.1.1.1 hop q

theorem hop_checked : Checked Bit (fun z : ℕ × Path => hop z.1 z.2) := by
  certify_cost [Checked.appendCell (F := Bit) (.scalar (.pair .index .index))]

theorem emit_checked : Checked Bit emit :=
  Checked.repeatUntil (.fst (.fst (.fst .arg))) hop_checked

variable {n e : ℕ} {d : Cells} {c : Color n} {t : Tape} {k : ℕ} {v : Fin n}

/-- Slot offsets on all parent links, including the zero self-loop of a root. -/
def Links (d : Cells) (e : ℕ) (p : Fin n → Bit) (x : Values) :=
  ∀ v w : Fin n, load d.1 v.val = w.val → x (e+v.val) = p v + p w

def Pinned (c : Color n) (p : Fin n → Bit) := ∀ v, p (c v) = 0

def Away (n e k : ℕ) := k < capacity n e ∧ ∀ v : Fin n, k ≠ e+v.val

def route (d : Cells) (e k : ℕ) (v : Fin n) (t : Tape) : Path :=
  (((n,e,k),d.1),v.val,t)

def Adds (d : Cells) (c : Color n) (e k : ℕ) (v : Fin n) (t u : Tape) :=
  ∀ (p : Fin n → Bit) (x : Values), Pinned c p → Links d e p (forward t x) →
    ∀ i, forward u x i = forward t x i + if k = i then p v else 0

theorem Adds.step {u : Tape} {w : Fin n} (b : Away n e k)
    (par : load d.1 v.val = w.val)
    (h : Adds d c e k w (t.push (e+v.val,k)) u) :
    Adds d c e k v t u := by
  intro p x z l i
  have ok : Links d e p (forward (t.push (e+v.val,k)) x) := by
    intro a b' eq
    simp [forward_push,update,b.2 a,l a b' eq]
  rw [h _ _ z ok,forward_push,update]
  simp only [l v w par]
  by_cases eq : k = i
  · simp [eq,add_assoc,CharTwo.add_self_eq_zero]
  simp [eq]

theorem climb (h : Valid c d) (b : Away n e k) (r fuel i : ℕ) (v : Fin n)
    (enough : r ≤ fuel) (short : n < 2^r * weight d v) (f : Fits (capacity n e) t) :
    let z := untilFrom hop fuel i (route d e k v t)
    z.1.1 = ((n,e,k),d.1) ∧ z.1.2.1 = (c v).val ∧ z.2 ≤ 20*r ∧
      z.1.2.2.size ≤ t.size+r ∧ Fits (capacity n e) z.1.2.2 ∧ Adds d c e k v t z.1.2.2 := by
  induction r generalizing v fuel i t with
  | zero =>
    rw [pow_zero,one_mul] at short
    exact (Nat.not_lt_of_le (h.bounded _) short).elim
  | succ r ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [untilFrom]
      by_cases s : c v = v
      · have eq : hop i (route d e k v t) = ((route d e k v t,true),4) := by
          simp [hop,route,Cost.bind,show Cost.read d.1 v.val 0 = (v.val,1)
            from Prod.ext (h.root v s).1 rfl,branch,Cost.eq,ret]
        rw [eq]
        simp only [ite_true,route,s]
        refine ⟨trivial,trivial,by omega,by omega,f,?_⟩
        intro p x z _ j
        have zv : p v = 0 := s ▸ z v
        simp [zv]
      obtain ⟨w,par,same,big⟩ := h.link v s
      have ne : v.val ≠ w.val := by
        intro eq
        rw [Fin.ext eq] at big
        have := h.positive w
        omega
      have next : n < 2^r * weight d w := by
        rw [pow_succ,mul_assoc] at short
        exact short.trans_le (Nat.mul_le_mul_left _ big)
      have step : hop i (route d e k v t) =
          ((route d e k w (t.push (e+v.val,k)),false),11) := by
        simp [hop,route,Cost.bind,show Cost.read d.1 v.val 0 = (w.val,1)
          from Prod.ext par rfl,branch,Cost.eq,ret,ne,add,frame,appendCell]
      rw [step]
      simp only [Bool.false_eq_true,ite_false]
      have ht := f.push (e+v.val,k) (by simp [capacity]; omega) b.1
      obtain ⟨a,o,u,l,fit,ad⟩ := ih fuel (i+1) w (by omega) next ht
      rw [Array.size_push] at l
      exact ⟨a,o.trans (congrArg Fin.val same),by omega,by omega,fit,ad.step b par⟩

theorem emit_spec (h : Valid c d) (b : Away n e k) (f : Fits (capacity n e) t) (v : Fin n) :
    let z := emit (route d e k v t)
    z.1.1 = ((n,e,k),d.1) ∧ z.1.2.1 = (c v).val ∧ z.2 ≤ 20*Time.width n ∧
      z.1.2.2.size ≤ t.size+Time.width n ∧ Fits (capacity n e) z.1.2.2 ∧
      Adds d c e k v t z.1.2.2 := by
  have hn : n ≠ 0 := v.pos.ne'
  have short : n < 2^(Nat.log 2 n + 1) * weight d v :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.le_mul_of_pos_right _ (h.positive v))
  obtain ⟨a,o,u,l,fit,ad⟩ :=
    climb h b _ n 0 v (Nat.log_lt_self _ hn) short f
  have lim := log_width hn
  exact ⟨a,o,u.trans (by omega),l.trans (by omega),fit,ad⟩

end GMP.Small
