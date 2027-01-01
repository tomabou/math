import FastLDMI.Armed.Exit

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {G H : Charge V K} {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}

structure Sane (C : Finset V) (m : V → V) : Prop where
  root : ∀ i ∈ C, m i ∈ sons C m

theorem Sane.of_surface (w : Surface P (inside C) b L) : Sane C b.m :=
  ⟨fun _ => source w⟩

theorem refine_part {g : V → V} (a : ∀ i ∈ C, ∀ j ∈ C, m i = m j → g i = g j)
    (h₀ : h ∈ C) (e : m h = h) :
    part (part C g (g h)) m h = part C m h := by
  ext i
  simp only [mem_part]
  exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,a i t.1 h h₀ (by
    exact t.2.trans e.symm)⟩,t.2⟩⟩

theorem regroup (G : Charge V K) (z : Sane C m)
    (a : ∀ i ∈ C, ∀ j ∈ C, x.m i = x.m j → m i = m j) :
    total G C x = ∑ i ∈ sons C m, total G (part C m i) x := by
  unfold total
  rw [← sum_fiberwise_of_maps_to (s:=sons C x.m) (t:=sons C m) (g:=m)
    (fun _ t => z.root _ (mem_sons.mp t).1)]
  apply sum_congr rfl
  intro i _
  have e : (sons C x.m).filter (fun j => m j = i) = sons (part C m i) x.m := by
    ext j; simp only [mem_filter,mem_sons,mem_part]; tauto
  rw [← e]
  apply sum_congr rfl
  intro j g
  obtain ⟨g,d⟩ := mem_filter.mp g
  have p := mem_sons.mp g
  rw [← d,refine_part a p.1 p.2]

theorem single (G : Charge V K) (z : h ∈ C) (a : ∀ i ∈ C, x.m i = h) :
    total G C x = tally G C h (x.nodes h) := by
  have s : sons C x.m = {h} := by
    ext j
    rw [mem_sons,mem_singleton]
    
    exact ⟨fun t => t.2.symm.trans (a j t.1),fun t => by subst j; exact ⟨z,a h z⟩⟩
  have e : part C x.m h = C := by ext; exact mem_part.trans ⟨And.left,fun t => ⟨t,a _ t⟩⟩
  rw [total,s,sum_singleton,e]

theorem congr_total (G : Charge V K) (u : ∀ i ∈ C, x.m i = y.m i)
    (w : ∀ i ∈ sons C x.m, x.nodes i = y.nodes i) :
    total G C x = total G C y := by
  have z : sons C x.m = sons C y.m := filter_congr fun i a => by rw [u i a]
  have k (i : V) : part C x.m i = part C y.m i := filter_congr fun i a => by rw [u i a]
  unfold total
  rw [← z]
  exact sum_congr rfl fun i a => by rw [k,w i a]


end
end FastLDMI.Armed
