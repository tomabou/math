import FastLDMI.Tier.Focus.Priority

/-! # Linear priority scans with a decreasing bound on openings -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Focus
open Polar Arbor Unroll Inventory Pulse Traverse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}
  {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Traverse.Entry V K}
  {u : Store V K} {es : List (Traverse.Entry V K)}

variable [DecidableEq K]

def scan (r : Axis V) (t : Policy) : ℕ → State V K → List (Entry V K) →
    Pulse (State V K × List (Entry V K))
  | 0, x, es => do
    let _ ← ref 0
    join x es
  | n+1, x, es => do
    let k ← minus (n+1) 1
    let z ← seek r t x
    Pulse.cases z (fun _ => join x es) fun v => do
      let d ← takeStep r x v
      let y ← fst d
      let s ← snd d
      let es' ← Pulse.cons s es
      let _ ← ref k
      scan r t n y es'

omit [Fintype V] in
theorem scan_time (r : Axis V) (t : Policy) (n : ℕ) (x : State V K) (es : List (Entry V K)) :
    (scan r t n x es).time ≤ 768*(n+1)*(r.len+1) := by
  induction n generalizing x es with
  | zero => simp only [scan,bind_time,ref_time,Pulse.join]; omega
  | succ n ih =>
    rw [scan,bind_time,bind_time,cases_time]
    have t := seek_time r t x
    split
    · simp only [minus,Pulse.join]; nlinarith
    next v _ =>
      have p := takeStep_time r x v
      have i := ih (takeStep r x v).val.1 ((takeStep r x v).val.2::es)
      simp only [bind_time,minus,fst,snd,Pulse.cons,ref_time]
      nlinarith

theorem scan_spec (r : Axis V) (n : ℕ) (es : List (Entry V K)) (u : Valid t x a b)
    (e : Fintype.card V ≤ n+Unroll.count x.toStripe) :
    ∃ y p q ds, (scan r t n x es).val = (y,ds++es) ∧ Walk t y p q ds x a b ∧
      Sorted t ds ∧ (barred t x → ∀ i ∈ ds, ¬big t i) := by
  induction n generalizing x a b es with
  | zero => exact ⟨x,a,b,[],rfl,.nil u (full_stop r u (by omega)),by simp [Sorted]⟩
  | succ n ih =>
    simp only [scan,bind_val,cases_val]
    have p := seek_spec r t x u.fixed
    cases m : (seek r t x).val with
    | none =>
      rw [m] at p
      exact ⟨x,a,b,[],rfl,.nil u p,by simp [Sorted]⟩
    | some v =>
      rcases v with ⟨h,l,f,B,c⟩
      rw [m] at p
      obtain ⟨p,d⟩ := p
      change Pick t x h l f B c at p
      change Wide t x h ∨ barred t x at d
      let z := (load r x h (l,f,B,c)).val
      have w : Opened t x a b h l z := ⟨u,p.fixed,p.allowed,load_correct r u p⟩
      obtain ⟨a',b',v,i,j⟩ := w.next
      obtain ⟨y,p₀,q,ds,s,m,r₁,t₁⟩ := ih (write x h l z::es) v (by have := w.progress; omega)
      have v₁ (b : barred t x) := t₁ (b.step w (b h l f B c p))
      refine ⟨y,p₀,q,ds++[write x h l z],?_,.snoc m w i j,r₁.snoc
        (d.imp (big_write ..).mpr v₁),?_⟩
      · simpa only [takeStep_val,Pulse.fst,Pulse.snd,Pulse.cons,List.append_assoc,
          List.cons_append,List.nil_append] using s
      intro b i n
      rcases List.mem_append.mp n with u|u
      · exact v₁ b i u
      obtain rfl := List.mem_singleton.mp u
      exact mt (big_write ..).mp (b _ _ _ _ _ p)


def run (r : Axis V) (t : Policy) (u : Store V K) (Y : Bin V K) := do
  let x ← seed r u Y
  let n ← ref r.len
  scan r t n x []

omit [Fintype V] in
theorem run_time (r : Axis V) (t : Policy) (u : Store V K) (Y : Bin V K) :
    (run r t u Y).time ≤ 820*(r.len+1)^2 := by
  have e := seed_time r u Y
  have g := scan_time r t r.len (seed r u Y).val []
  simp only [run,bind_time,ref_time,ref_val]
  nlinarith

theorem run_spec (r : Axis V) (z : t.within 0) (w : Cache P Y All u M)
    (v : Account t.threshold Y All a b) :
    let p := (run r t u Y).val
    ∃ c d, Walk t p.1 c d p.2 (beginFrom u Y) a b ∧ Sorted t p.2 := by
  have k := initial z w v
  obtain ⟨y,p,q,es,m,h,j,_⟩ := scan_spec r r.len [] k (by rw [r.length_eq]; omega)
  simp only [run,bind_val,ref_val,seed_val,m,List.append_nil]
  exact ⟨p,q,h,j⟩



end
end FastLDMI.Tier.Focus
