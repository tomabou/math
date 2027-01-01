import FastLDMI.DNSClock.Command
import FastLDMI.CounterAudit.Children

namespace FastLDMI.DNSClock
open Arms Arms.DNS CounterAudit
open CounterAudit.Sizes
open FastLDMI.Arms.Dag (Measured)

noncomputable section
variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V]

/-! Only the tag and, on continuation, the state and scalar counter reach the
next iteration. The budget equation shows where its five counter operations fit. -/

section

theorem counter (D : Mode V K) (m k : ℕ) (a : Sizes.State V) :
    (Sizes.previous (k+1)).events.length ≤ (command D m a).time := by
  have h := Sizes.command_reserved (rules D) m a
  rw [command_eq]
  cases e : Sizes.command (rules D) m a with
  | stop u => exact (show 5 ≤ Search.tick by decide)
  | step y t =>
    rw [e] at h
    exact h

def run (D : Mode V K) (m : ℕ) : ℕ → Sizes.State V → Response V
  | 0,a => ⟨(a.root,none),Search.tick⟩
  | k+1,a =>
    let z := command D m a
    match z.result with
    | .stop u => ⟨(a.root,u),z.time⟩
    | .next y =>
      let p := Sizes.previous (k+1)
      let r := run D m p.value y
      ⟨r.result,z.time+r.time⟩

theorem run_eq (D : Mode V K) (m k : ℕ) (a : Sizes.State V) :
    run D m k a = Sizes.run (rules D) m k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have b := counter D m k a
    rw [run,Sizes.run,command_eq]
    rw [command_eq] at b
    cases e : Sizes.command (rules D) m a with
    | stop => rfl
    | step y t =>
      rw [e] at b
      change 5 ≤ t at b
      simp only [seen,Sizes.previous,Nat.add_sub_cancel,ih,
        List.length_cons,List.length_nil]
      rw [Nat.sub_add_cancel b]

theorem run_ok (D : Mode V K) {e : Operations V} (h : Match (rules D) e)
    (m k : ℕ) (a : Search V) :
    run D m k (state a) = observe project (Search.run e m k a) := by
  rw [run_eq,Sizes.run_ok h]

theorem high_run (B : Matrix V V K) (mate : V → V) (adj : V → List V)
    (n m k : ℕ) (a : Search V) :
    run (.high B mate (rows adj) n) m k (state a) =
      observe project (Search.run (highOps B mate adj n) m k a) := by
  apply run_ok
  rw [high_eq]
  exact Sizes.high_ok ..

theorem low_run (B : Matrix V V K) (root : V → Bool) (F : V → Stamp V)
    (mate : V → V) (adj : V → List V) (n m k : ℕ) (a : Search V) :
    run (.low B root F mate (rows adj) n) m k (state a) =
      observe project (Search.run (lowOps B root F mate adj n) m k a) := by
  apply run_ok
  rw [low_eq]
  exact Sizes.low_ok ..

def attempt (D : Mode V K) (n : ℕ) (l : Sized V) (s : Sizes.Tree V) : Response V :=
  let a := Sizes.start (rules D) l.data s
  let k := (2*n+3)*l.size+1
  let z := run D l.size k a.result
  ⟨z.result,a.time+z.time+16⟩

theorem attempt_eq (D : Mode V K) (n : ℕ) (l : Sized V) (s : Sizes.Tree V) :
    attempt D n l s = Sizes.attempt (rules D) n l s := by
  simp only [attempt,Sizes.attempt,run_eq]

end

/-! The remaining callers pass the computed adjacency and its size to both
searches. Disabled vertices are removed from the segment returned by doubling. -/

section

def scan (B : Matrix V V K) (a : ℕ) :
    List V → Sizes.Tree V → Measured ((Sizes.Tree V × (V → Sized V)) × ℕ)
  | [],s => ⟨((s,fun _ => ⟨[],0⟩),0),4⟩
  | i::l,s =>
    let c := collect B i i 0 (3*a+1) s
    let u := scan B a l c.result.1
    let z := Sizes.successor u.result.2
    ⟨((u.result.1.1,Function.update u.result.1.2 i c.result.2),z.value),
      c.time+u.time+(16+z.events.length)⟩

theorem scan_eq (B : Matrix V V K) (a : ℕ) (l : List V) (s : Sizes.Tree V) :
    scan B a l s = Sizes.scan B a l s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => simp only [scan,Sizes.scan,collect_eq,ih]

def threshold (B : Matrix V V K) (m : V → V) (v : V) (a : ℕ)
    (l : List V) (s : Sizes.Tree V) : Response V :=
  let z := scan B a l s
  let adj := z.result.1.2
  let xs := (⟨l,z.result.2⟩ : Sized V)
  let p := attempt (.high B m adj a) (ceiling a) xs z.result.1.1
  let r := Sizes.sources adj a v l
  let f := Sizes.breadth r.result (DNS.row m (Sizes.ptr adj)) a xs
  let q := attempt (.low B r.result f.result m adj a) (ceiling a) xs p.result.1
  ⟨(q.result.1,priority p.result.2 q.result.2),z.time+p.time+r.time+f.time+q.time+trialFee⟩

theorem threshold_eq (B : Matrix V V K) (m : V → V) (v : V) (a : ℕ)
    (l : List V) (s : Sizes.Tree V) :
    threshold B m v a l s = Sizes.threshold B m v a l s := by
  simp only [threshold,Sizes.threshold,scan_eq,attempt_eq,high_eq,low_eq]

def doubled (B : Matrix V V K) (m : V → V) (v : V) (l : List V) :
    ℕ → ℕ → Sizes.Tree V → Measured (Sizes.Tree V × List V)
  | n,a,s =>
    let p := threshold B m v a l s
    match p.result.2,n with
    | some u,_ => ⟨(p.result.1,u),p.time+20⟩
    | none,0 => ⟨(p.result.1,[]),p.time+20⟩
    | none,b+1 =>
      let k := Sizes.previous (b+1)
      let j := Sizes.pair a
      let r := doubled B m v l k.value j.value p.result.1
      ⟨r.result,p.time+(11+k.events.length+j.events.length)+r.time⟩

theorem doubled_eq (B : Matrix V V K) (m : V → V) (v : V) (l : List V)
    (n a : ℕ) (s : Sizes.Tree V) :
    doubled B m v l n a s = Sizes.doubled B m v l n a s := by
  induction n generalizing a s with
  | zero =>
    rw [doubled.eq_def,Sizes.doubled.eq_def]
    simp only [threshold_eq]
    cases (Sizes.threshold B m v a l s).result.2 <;> rfl
  | succ n ih =>
    rw [doubled.eq_def,Sizes.doubled.eq_def]
    simp only [threshold_eq]
    cases (Sizes.threshold B m v a l s).result.2 with
    | some u => rfl
    | none =>
      simp only [Sizes.previous,Nat.add_sub_cancel,ih]

def divideAt (B : Matrix V V K) (m : V → V) (xs : List V) (k : ℕ) (v : V)
    (l : List V) (s : Sizes.Tree V) : Measured (Halves V K) :=
  let a := doubled B m (l.headD v) l k 1 s
  let w := Sizes.orderedBySize l a.result.2
  let f := factor B w.result.1.data w.result.2.data
  let t := trim B xs w.result.1.data a.result.1
  ⟨⟨w.result.1,w.result.2,f.result,t.result⟩,a.time+w.time+f.time+t.time+30⟩

theorem divideAt_eq (B : Matrix V V K) (m : V → V) (xs : List V) (k : ℕ) (v : V)
    (l : List V) (s : Sizes.Tree V) :
    divideAt B m xs k v l s = Sizes.divideAt B m xs k v l s := by
  simp only [divideAt,Sizes.divideAt,doubled_eq,trim_eq]

theorem cut_ok (B : Matrix V V K) (m : V → V) (xs : List V) (k : ℕ) (v : V)
    (l : List V) (s : Seg V) :
    divideAt B m xs k v l (encode s) = observe Sizes.halves (DNS.cut B m xs k v l s) := by
  rw [divideAt_eq,Sizes.divideAt_ok]

end

end
end FastLDMI.DNSClock
