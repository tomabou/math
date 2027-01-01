import FastLDMI.Pulse.Core

/-! # Counting and adding over a mask by single-bit reads -/
open LDMI Finset
namespace FastLDMI.Pulse
variable {V : Type} [DecidableEq V] {n : ℕ}

def sumOn (d : Axis V) (s : Finset V) (f : V → Pulse ℕ) :=
  roll d.indices (fun i => do
    let b ← bit s i
    test b (fun _ => f i) (fun _ => ref 0)) 0 plus

theorem sumOn_val (d : Axis V) (s : Finset V) (f : V → Pulse ℕ) :
    (sumOn d s f).val = ∑ i ∈ s, (f i).val := by
  have e : d.indices.toFinset.filter (fun i => i ∈ s) = s := by ext; simp [d.contains]
  have h : (∑ i ∈ d.indices.toFinset.filter (fun i => i ∈ s), (f i).val) = _ := sum_filter _ _
  rw [e,List.sum_toFinset _ d.nodup] at h
  rw [sumOn,roll_val,h]
  suffices ∀ l : List V,
      l.foldr (fun i a => (if i ∈ s then (f i).val else 0)+a) 0 =
        (l.map fun i => if i ∈ s then (f i).val else 0).sum by
    simpa only [bind_val,bit,test_val,decide_eq_true_eq,ref_val,plus] using this d.indices
  intro l; induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem sumOn_le (d : Axis V) (s : Finset V) {f : V → Pulse ℕ}
    (h : ∀ i, (f i).time ≤ n) :
    (sumOn d s f).time ≤ 3 + d.len*(n+16) := by
  unfold sumOn
  refine roll_le (n:=n+7) (m:=3) _ _ _ ?_ (fun _ _ => le_rfl)
  intro i
  rw [bind_time,test_time]
  have := h i
  simp only [bit,ref_time,decide_eq_true_eq]
  split <;> omega

def countOn (d : Axis V) (s : Finset V) (f : V → Pulse Bool) :=
  sumOn d s fun i => do
    let b ← f i
    test b (fun _ => ref 1) (fun _ => ref 0)

theorem countOn_val (d : Axis V) (s : Finset V) (f : V → Pulse Bool) :
    (countOn d s f).val = (s.filter fun i => (f i).val).card := by
  simp only [countOn,sumOn_val,bind_val,test_val,ref_val]
  rw [← sum_filter]; simp

theorem countOn_le (d : Axis V) (s : Finset V) {f : V → Pulse Bool}
    (h : ∀ i, (f i).time ≤ n) :
    (countOn d s f).time ≤ 3 + d.len*(n+20) := by
  apply sumOn_le (n:=n+4)
  intro i; simp only [bind_time,test_time,ref_time,ite_self]
  have := h i; omega

def collect (d : Axis V) (s : Finset V) :=
  roll d.indices (fun i => do
    let b ← bit s i
    join b i) [] fun v l => do
      let b ← fst v
      let i ← snd v
      test b (fun _ => cons i l) (fun _ => ref l)

theorem collect_val (d : Axis V) (s : Finset V) :
    (collect d s).val = d.indices.filter (fun i => decide (i ∈ s)) := by
  rw [collect,roll_val]
  simp only [bind_val,test_val,join,bit,fst,snd,cons,ref_val]
  generalize d.indices = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons,List.filter_cons,ih]

theorem collect_le (d : Axis V) (s : Finset V) :
    (collect d s).time ≤ 3 + d.len*27 := by
  refine roll_le (n:=8) (m:=13) _ _ _ (fun _ => le_rfl) ?_
  intro a b
  simp only [bind_time,fst,snd,test_time,ref_time,cons]
  split <;> decide

end FastLDMI.Pulse
