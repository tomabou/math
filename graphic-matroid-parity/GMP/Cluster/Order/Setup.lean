import GMP.Cluster.Order.Invert

/-!
# Completed cluster records and their inverse map
-/

namespace GMP.Cluster.Order

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode GMP.Cluster.Rake

/-- Number of leaves, number of nodes, node records, leaf rank to slot. -/
abbrev Output := (ℕ × ℕ) × Table × Array ℕ

def lengths (n : ℕ) :=
  Cost.bind (Cost.mul 2 n) fun l =>
  Cost.bind (Cost.add l 1) fun count =>
  Cost.bind (Cost.mul 4 n) fun k =>
  Cost.bind (Cost.add k 1) fun total =>
  ret (count,total)

def setup (s : Rake.Output) : Run Output :=
  Cost.bind (lengths s.1.1) fun len =>
  Cost.bind (scan (len.2,s.2)) fun m =>
  Cost.bind (invert len.1 (readRank m)) fun rev =>
  ret (len,m,rev)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedSetup : Checked F (fun s => keep s (setup s)) := by
  have mv : Move F (fun z : Rake.Output × ℕ × ℕ => ((z.1.1,z.2),z.2.2,z.1.2)) := by
    certify_cost
  have run := Checked.input mv (.frame (checkedScan (F := F)))
  have rev := checkedInvert (n := fun z : (Comb.Data × ℕ × ℕ) × Data × Table => z.1.2.1)
    (by certify_cost) ((readsRank (F := F)).focus (.snd (.snd .arg)))
  have out : Move F (fun z : ((Comb.Data × ℕ × ℕ) × Data × Table) × Array ℕ =>
      ((z.1.1.1,z.1.2.1.2),z.1.1.2,z.1.2.2,z.2)) := by certify_cost
  unfold setup
  apply letKeep
  · certify_cost
  exact .pipe run (.pipe rev (.value out))

end Syntax

structure Arranged (N H : ℕ) (f : Shape) (p : Journal) (x : Output) : Prop where
  leaves : x.1.1 = N
  size : x.1.2 = limit N
  tree : Diagram N H f p x.2.1
  inverse : Inverse N (rank x.2.1) x.2.2

theorem lengths_eq (n : ℕ) : lengths n = ((2*n+1,limit (2*n+1)),8) := by
  have eq : limit (2*n+1) = 4*n+1 := by unfold limit; omega
  rw [eq]
  rfl

theorem setup_spec {n : ℕ} {high : ℕ → ℕ} {s : Rake.Output} (h : Expanded n high s) :
    let z := setup s
    (∃ p, Arranged (2*n+1) (rounds n) (shapeOf s.1) p z.1) ∧ z.2 ≤ 100+180*n := by
  obtain ⟨p,tree,get⟩ := h.plan
  have src : Source (2*n+1) (rounds n) (shapeOf s.1) p s.2 := ⟨tree,get⟩
  obtain ⟨placed,price⟩ := src.scan
  have d : Diagram (2*n+1) (rounds n) (shapeOf s.1) p _ := ⟨tree,placed⟩
  obtain ⟨inv,c⟩ := invert_spec (key := readRank _) (c := 2)
    d.perm (fun _ _ => rfl) (fun _ _ => le_rfl)
  simp only [setup,Cost.bind,lengths_eq,h.count,ret]
  refine ⟨⟨p,⟨rfl,rfl,d,inv⟩⟩,?_⟩
  unfold limit at *
  omega

end GMP.Cluster.Order
