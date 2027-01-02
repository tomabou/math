import NR15.Tier.IdChoice
import NR15.Tier.IeSupport
import NR53.ExtractFit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Extract
open Matrix Finset Skew Skew.Fan Wedge Ordinary Force Rack
variable {F U H : Type} [Field F] {N : ℕ}
  {D : Skew.Family F (Fin N) U} {R : Hubs D H} {S : Set H}
  {x : Loom F} {d : Fan (Fin N) (Fin x.a) (Fin x.h)}
  {a : ArrayFor d (Fin x.c) x.tray} {y : Answer}
  {ι : Fin x.c ⊕ Fin x.h → Fin N} {T P : Finset U}


theorem variable_union {G : Set (Fin x.c)} {C : Set (Fin x.a)} :
    a.root G C (x.left y) =
      (↑(fixed a y) : Set (Fin N)) ∪ support d (pureAt a) G C := by
  ext i
  constructor
  · rintro (⟨j|j,t,rfl⟩|e)
    · exact .inr (.inl ⟨j,t,rfl⟩)
    · exact .inl (fixed_iff.mpr ⟨j,(mem_sdiff.mp (show j.val ∈ loose x.r x.k \ x.left y from t)).2,rfl⟩)
    · exact .inr (.inr e)
  · rintro (t|e)
    · obtain ⟨j,v,rfl⟩ := fixed_iff.mp t
      exact .inl ⟨.inr j,mem_sdiff.mpr ⟨j.property,v⟩,rfl⟩
    · rcases e with ⟨j,t,rfl⟩|s
      · exact .inl ⟨.inl j,t,rfl⟩
      exact .inr s

theorem port_base {Z : Finset (Fin N)} :
    Set.range (injectPorts R Z T) =
    (↑Z : Set (Fin N)) ∪ Set.range (R.port T) := by
  ext i
  constructor
  · rintro ⟨i|i,rfl⟩
    · exact .inl i.property
    exact .inr ⟨_,rfl⟩
  · rintro (m|⟨k,rfl⟩)
    · exact ⟨.inl ⟨i,m⟩,rfl⟩
    exact ⟨.inr k,rfl⟩

theorem size_support (a : ArrayFor d (Fin x.c) x.tray) (G : Set (Fin x.c)) (C : Set (Fin x.a)) :
    (support d (pureAt a) G C).ncard = G.ncard*2+C.ncard := by
  have h : {i : Fin x.c × Bool | i.1 ∈ G} = G ×ˢ (Set.univ : Set Bool) := by ext;simp
  have q : Function.Injective (pureAt a) := fun _ _ t => Sum.inl.inj (a.inj t)
  have v : Disjoint (pureAt a '' (G ×ˢ Set.univ)) (d.pos '' C) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,_,rfl⟩ ⟨j,_,t⟩
    exact a.separate j (.inl i) t
  rw [support,h,Set.ncard_union_eq v,Set.ncard_image_of_injective _ q,
    Set.ncard_image_of_injective _ d.inj,Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,
    Fintype.card_bool]

theorem port_count (v : Function.Injective (R.port T)) :
    (Set.range (R.port T)).ncard = T.card*2 := by
  rw [Set.ncard_range_of_injective v,Nat.card_eq_fintype_card]
  simp [Skew.Ports]

theorem Allocation.capped (h : Allocation R S a ι)
    (b : Loom.Nearest a D.B y)
    (u : Set.range (R.port T) =
      support d (pureAt a) (x.pureChoices y) (x.picked y))
    (t : invertible R (fixed a y) T)
    (v : Wedge.confined R S P) (p : invertible R (fixed a y) P) :
    T.card ≤ 2*P.card := by
  have g := Groups.port_inj p
  have w := Front.ports_balanced g
  have c : ∀ i ∈ Set.range (R.port P), R.ofAxis i ∈ S := by
    rintro _ ⟨i,rfl⟩
    rw [R.port_tag]
    exact v _ i.1.property
  have j := h.support_eq c w
  have k := b.fewest (G:={i | pureAt a (i,false) ∈ Set.range (R.port P)}) (h.options c w)
    (by rw [variable_union,j,← port_base];exact p.2)
  have m := port_count g
  rw [← j,size_support] at m
  have e := port_count (Groups.port_inj t)
  rw [u,size_support] at e
  omega

theorem Table.capped [Fintype U] {b : Book.Argument F}
    {m : Format (Fin N) (Key (Fin x.a) (Fin x.h)) F D.B x.2.1}
    (k : Table b a m) (h : Allocation R S a ι) (v : Loom.Nearest a D.B y) :
    ∃ T, Groups.RootFit (Book.fill b y) R S (fixed a y) T (Book.input b).data ∧
      ∀ P, Wedge.confined R S P → invertible R (fixed a y) P → T.card ≤ 2*P.card := by
  obtain ⟨T,t⟩ := k.ready h v.toOffered
  refine ⟨T,t,fun P => h.capped v ?_ t.valid⟩
  have a₁ : Set.range (injectPorts R (fixed a y) T) =
      a.root (x.pureChoices y) (x.picked y) (x.left y) :=
    Set.ext fun i => (t.used i).symm.trans (k.read i)
  rw [port_base,variable_union] at a₁
  ext i
  constructor
  · intro g
    have p : i ∈ (↑(fixed a y) : Set (Fin N)) ∪ Set.range (R.port T) := .inr g
    rw [a₁] at p
    apply p.resolve_left
    intro e
    obtain ⟨j,rfl⟩ := g
    exact h.excluded e (by rw [R.port_tag];exact t.inside _ j.1.property)
  · intro g
    have p : i ∈ (↑(fixed a y) : Set (Fin N)) ∪
        support d (pureAt a) (x.pureChoices y) (x.picked y) := .inr g
    rw [← a₁] at p
    exact p.resolve_left (fun e => h.excluded e (h.inside g))

end NR53.Recovery.Extract
