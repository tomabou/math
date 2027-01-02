import NR15.Root.MdDurable
import NR15.Root.MdShelf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Weave
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m t o i k : ℕ}
  {Q : FamilyOut F (Fin n)} {c : Upper (Fin n)}
  {π p s : Fin n → ℤ} {ρ : Fin n → Fin n} {χ : Fin n → Bool} {r : Bool}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {V : Grid F} {K H : Form F (Fin n → F)}
  {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {a b : Slip F (Fin n)} {X Y : List (Slip F (Fin n))} {L : Set (Fin n)}
  {lit : Mem Bool} 

/-- Adjacent links are enough to control an entire chain of equal dark supports. -/
def Adjacent (κ : Archive F (Fin n)) (χ : Fin n → Bool) :=
  ∀ o a b, Has κ o a → Has κ (o+1) b →
    a.center ∈ a.domain → Packing.IndexStack.wide a.center a.domain → a.domain ⊆ b.domain →
    agree χ b.domain a.domain → linked χ a.center b.center

theorem prior (u : Adjacent κ χ) (v : Read κ o X)
    (d : Has κ (o+X.length) b) (x : Ribbon χ b.domain (X.map stamp))
    (w : ∀ t ∈ X.map stamp, ¬Tiny t.1) :
    ∀ t ∈ X.map stamp, below χ t b.domain b.center := by
  intro t e
  refine ⟨(x.inside e).2.2,?_⟩
  intro wide eq
  cases X with
  | nil => simp at e
  | cons a X =>
    have a₁ : stamp a ∈ (a::X).map stamp := List.mem_cons_self
    obtain ⟨_,m,i,l,h⟩ := x.live a₁ (w _ a₁)
    have r := (x.inside a₁).2.2
    have q : below χ t a.domain a.center := by
      rcases List.mem_cons.mp e with g|g
      · rw [g]
        exact ⟨Set.Subset.rfl,fun _ _ => .inl rfl⟩
      exact x.pair (List.Sublist.cons_cons _ (List.singleton_sublist.mpr g)) l (eq i (r l) h)
    have y : linked χ t.2 a.center := q.2 wide (fun j j₀ => eq j (r j₀))
    rw [List.length_cons,Nat.add_succ] at d
    exact y.trans (u _ _ b v.1 d (x.inside a₁).1 m r (fun j z u => q.1 (eq _ z u)))

structure Chart (κ : Archive F (Fin n)) (χ : Fin n → Bool)
    (o : ℕ) (L : Set (Fin n)) (t : ℕ) (X : List (Slip F (Fin n))) : Prop where
  len : X.length = t
  read : Read κ o X
  row : Ribbon χ L (X.map stamp)
  size : ∀ t ∈ X.map stamp, ¬Tiny t.1

theorem join {G : Set (Fin n)}
    (v : Chart κ χ o L t X) (w : Chart κ χ (o+t) G m Y)
    (e : Disjoint L G) : Chart κ χ o (L ∪ G) (t+m) (Y++X) := by
  refine ⟨by rw [List.length_append,v.len,w.len,Nat.add_comm],?_,?_,?_⟩
  · rw [read_append,v.len]
    exact ⟨w.read,v.read⟩
  · rw [List.map_append]
    exact .merge v.row w.row e
  intro u x
  rw [List.map_append,List.mem_append] at x
  exact x.elim (w.size _) (v.size _)

def WideAt (κ : Archive F (Fin n)) :=
  ∀ o < κ.count, ¬Tiny {i | κ.zone o i}

theorem raise (v : Chart κ χ o b.domain t X) (r : Has κ (o+t) b)
    (u : Adjacent κ χ) (w : WideAt κ) (d : binary χ b.domain)
    (p : b.center ∈ b.domain) : Chart κ χ o b.domain (t+1) (b::X) := by
  rw [← v.len] at r
  have g : ¬Tiny b.domain := by
    have z : {i | κ.zone (o+X.length) i} = b.domain := Set.ext r.area
    exact z ▸ w _ r.valid
  refine ⟨by rw [List.length_cons,v.len],⟨r,v.read⟩,
    .root v.row p d (prior u v.read r v.row v.size),?_⟩
  intro t q
  rcases List.mem_cons.mp q with rfl|q
  · exact g
  exact v.size t q

set_option maxHeartbeats 1200000 in
theorem chart (u : Adjacent κ χ) (w : WideAt κ)
    (m : Upper.Kept κ.Known r o c ρ π p s Q A₀)
    (a : Ripe c) (f : c.FitsLeaves π s)
    (g : ∀ i ∈ c.zone, s i = signs χ i) :
    ∃ X, Chart κ χ o c.zone c.nodes X := by
  induction m with
  | real _ => exact ⟨[],a.symm,trivial,.nil,fun _ h => by simp at h⟩
  | cut => exact ⟨[],rfl,trivial,.nil,fun _ h => by simp at h⟩
  | merge _ _ e ih jh =>
    obtain ⟨X,y⟩ := ih a.1 f.1 (fun i h => g i (.inl h))
    obtain ⟨Y,z⟩ := jh a.2 f.2 (fun i h => g i (.inr h))
    exact ⟨_,join y z e⟩
  | @raise o c ρ π p s P B l j v h A q pos held allow law off cross small bound all entry ih =>
    obtain ⟨X,z⟩ := ih a f g
    let b : Slip F (Fin n) := ⟨c.zone,j,p j,l,v⟩
    have t : Has κ (o+c.nodes) b := has_iff.mpr entry
    have r : ¬Tiny c.zone := by
      have e : {i | κ.zone (o+c.nodes) i} = c.zone := Set.ext entry.area
      exact e ▸ w _ entry.valid
    refine ⟨_,raise (b:=b) z t u w ?_ held⟩
    have m := Upper.Kept.raise q pos held allow law off cross small bound all entry
    obtain ⟨i,x,y⟩ := prominent_live m.clean.build f trivial r
    intro l
    exact (y ((g i x).trans (by simp [signs,l _ x]))).elim
  | adjust _ _ e ih =>
    exact ih a (f.congr (fun _ r => ⟨(e _ r).1.symm,(e _ r).2.2.1.symm⟩))
      (fun _ r => (e _ r).2.2.1.trans (g _ r))

theorem compact (u : Adjacent (orderTag n μ) (colors n lit)) (w : Wide n μ)
    (m : Upper.Kept (orderTag n μ).Known r 0 c ρ π p (signs (colors n lit)) Q A₀)
    (t : μ.1 = c.nodes) (a : Ripe c) (f : c.FitsLeaves π (signs (colors n lit))) :
    Bands.Compact n lit μ := by
  obtain ⟨X,v⟩ := chart u w m a f (fun _ _ => rfl)
  exact ⟨_,X,⟨t.trans v.len.symm,v.read⟩,v.row,v.size⟩

end NR15.Root.Weave
