import NR15.Root.HallExpand

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}

def Guard (K : Matrix I I F) (S X : Finset I) (y : I → F) :=
  (∀ i ∈ S, y i = 0) ∧ On X (K *ᵥ y)

def Offset (K : Matrix I I F) (S : Finset I) (e : ℕ → Role I F) (i : ℕ) (x : I → F) :=
  ∃ y z, Unseen (domain e i) (weight e i) y ∧ Guard K S (e i).area z ∧ x = y+z

theorem ordinary (m : Unseen (domain e i) (weight e i) x) : Offset K S e i x :=
  ⟨_,0,m,⟨fun _ _ => rfl,by rw [mulVec_zero]; exact fun _ _ => rfl⟩,(add_zero _).symm⟩

theorem foreign (m : Guard K S (e i).area x) : Offset K S e i x :=
  ⟨0,_,⟨fun _ _ => rfl,dotProduct_zero _⟩,m,(zero_add _).symm⟩

theorem Guard.shift (n : l ∉ S) (a : Socket K l m) (p : m ∈ X) (r : F) :
    Guard K S X (r • axis F l) := by
  refine ⟨fun i u => by rw [Pi.smul_apply,axis,Pi.single_eq_of_ne (fun e : i = l => n (e ▸ u)),smul_zero],?_⟩
  intro i v
  rw [mulVec_smul,Pi.smul_apply,mulVec,dot_axis,a.col,ite_eq_right (fun e : i = m => v (e.symm ▸ p)),smul_zero]

theorem Guard.link (a : Guard K S X y) (b : ∀ i ∈ X, x i = 0) : Hollow.link K x y = 0 := by
  rw [Hollow.link,dotProduct_comm,dot_on (b:=0) a.2 b,dotProduct_zero]

theorem Guard.of_on (d : Disjoint S Q) (p : ∀ i ∈ Q, ∃ j ∈ X, Socket K i j) (q : On Q y) :
    Guard K S X y := by
  refine ⟨fun i m => q _ (disjoint_left.mp d m),fun i m => ?_⟩
  change K i ⬝ᵥ y = 0
  rw [dotProduct_comm,dot_on (b:=0) q,dotProduct_zero]
  intro l t
  obtain ⟨j,b,a⟩ := p _ t
  exact (a.col _).trans (ite_eq_right (fun e : i = j => m (e.symm ▸ b)))

theorem Offset.avoid (w : File K h ρ S U R V e) (p : i ∈ V)
    (m : Offset K S e i x) (s : l ∈ S) (n : l ∉ (e i).area) : x l = 0 := by
  obtain ⟨y,z,d,g,rfl⟩ := m
  rw [Pi.add_apply,d.1 l (fun a => n ((w.valid _ p).contained a)),
    g.1 l s,add_zero]

end NR15.Root.Hall
