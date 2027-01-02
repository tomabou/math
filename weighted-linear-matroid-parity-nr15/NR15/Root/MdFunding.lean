import NR15.Root.MdReachable
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Rank
open NR53 Wedge Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Ledger
open Wedge.Spin.Deferred.Ledger.Masks Palette NR53.Phys NR53.Repair.Actual
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}
open NR53.Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}
variable {v₀ v₁ : Extension F}
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}
open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}
variable {w₁ d₁ t₁ : ℤ}
open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}


open Phys Reader

variable {b₂ : Folio F} {n₀ : Notice F} {M₀ : ℕ}
  {m₀ N₂ H₂ b₀ q₀ : ℕ} {lit : Mem Bool}


theorem effort_mask {l : List (Fin m)} (s : c₀.size = m)
    (r : ∀ i : Fin m, c₀.chosen i.val = true ↔ i ∈ l) : effort c₀ ≤ l.length := by
  refine le_trans ?_ (List.toFinset_card_le l)
  rw [effort,s]
  refine le_trans ?_ (card_image_le (f:=Fin.val))
  apply card_le_card
  intro j h
  obtain ⟨t,u⟩ := mem_filter.mp h
  exact mem_image.mpr ⟨⟨j,mem_range.mp t⟩,List.mem_toFinset.mpr ((r _).mp u),rfl⟩

theorem contact_effort (s : Port c₀ e B l₁ Z₀ G) :
    effort c₀ ≤ Z₀.length + 2*l₁.length := by
  have q (l : List V) : (B.sockets.positions l).length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons a l u => simp [Slots.positions,u];omega
  apply (effort_mask s.exactMap.size_eq s.mask).trans
  simp [wholeList,q]

theorem funds
    (v : Detailed n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ U₁ l₁ Z₀ H₀ c₀ c₁ x y)
    (t : Margins n₀.raw N₂ H₂ M₀)
    (b : m ≤ N₂) (w : n ≤ N₂)
    (c : Z₀.length + 2*l₁.length ≤ 128*(H₂*H₂)) :
    Funded (n₀.script.1,n₀.choices,c₀,c₁) (4096*N₂) (64*H₂) (8*M₀)
      (Z₀.length+2*l₁.length) := by
  refine ⟨t.admit v.maps.inside ?_ ?_ (contact_effort v.high) c,
    t.admit v.maps.inside ?_ ?_ ?_ c,by rw [Nat.cast_mul (4096:ℕ),Nat.cast_ofNat]; exact t.cost⟩
  · rw [v.high.exactMap.size_eq]
    unfold Ledger.span
    omega
  · exact ⟨_,_,_,(v.maps.prepare v.prepared v.earlier v.high.exactMap x).actual⟩
  · rw [v.low.exactMap.size_eq];omega
  · exact ⟨_,_,_,(v.maps.prepare v.prepared v.earlier v.low.exactMap y).actual⟩
  · exact (effort_mask v.low.exactMap.size_eq
      (l:=Z₀) (fun i => (v.low.mask i).trans (v.active i).symm)).trans (by omega)

theorem ever {lit₂ : Mem Bool} {L : Set (Fin n)} (h : ∀ i : Fin n, i ∈ L → (∃ t < w.1, w.2 t = i.val) →
    lit i.val = true ∨ lit₂ i.val = true)
    (t : #(Bands.rows (Bands.colors n lit) L) ≤ b₀)
    (u : #(Bands.rows (Bands.colors n lit₂) L) ≤ b₀+2) :
    #(univ.filter fun i : Fin n => i ∈ L ∧ ∃ t < w.1, w.2 t = i.val) ≤ 2*b₀+2 := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans ((add_le_add t u).trans (by omega)))
  intro i s
  obtain ⟨a,y,d⟩ := mem_filter.mp s
  rcases h i y d with g|g
  · exact mem_union_left _ (mem_filter.mpr ⟨a,y,g⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨a,y,g⟩)

theorem each_watch
    (v : Agenda.Source b₂.orders B γ j₁ b₂.upper b₂.tape base)
    (i : Fin m) (d : ∃ t < b₂.watch.1, b₂.watch.2 t = i.val) :
    ∃ g, j₁ g = i := by
  obtain ⟨j,h,q⟩ := d
  obtain ⟨g,p⟩ := v.names.get j h
  change tab 0 b₂.cut.1 (fun k => b₂.current (b₂.cut.2 k)) j = i.val at q
  change j < b₂.cut.1 at h
  rw [tab_in _ _ h,← show B.rank g = b₂.cut.2 j from p,
    show b₂.current (B.rank g) = (j₁ g).val from v.current g] at q
  exact ⟨g,Fin.ext q⟩

theorem each_request (s : b₂.dim = n)
    (a : ∀ i : Fin n, b₂.old i.val = i.val)
    (i : Fin n) (d : ∃ t < b₂.requests.1, b₂.requests.2 t = i.val) :
    b₂.mask i.val = true := by
  have l : Lists b₂.mask n b₂.active := by rw [Folio.active,s];exact enumerate_spec ..
  obtain ⟨j,h,q⟩ := d
  change j < b₂.active.1 at h
  change tab 0 b₂.active.1 (fun k => b₂.old (b₂.active.2 k)) j = i.val at q
  rw [tab_in _ _ h,a ⟨_,(l.valid _ h).1⟩] at q
  rw [← q];exact (l.valid _ h).2

theorem pinned (v : Agenda.Source b₂.orders B γ j₁ b₂.upper b₂.tape base)
    (p : pinSet b₂.orders.plan.ends k = true) :
    ∃ g, base g+(γ g).nodes = k := by
  obtain ⟨i,t,h⟩ := (pinSet_spec ..).mp p
  obtain ⟨g,q⟩ := v.record.ends.get i t
  exact ⟨g,q.trans h⟩


variable [NeZero n] {Δ : Set (Fin n)} {x₀ : Upper (Fin n)} {ρ : Fin n → Fin n} {π₁ : Fin n → ℤ} {r₁ : Mem Bool} {d₁₀ : Postorder.Split.Table} {md : Mem ℕ}
local notation "emb" => Function.Embedding.refl (Fin n)
theorem active_watched (v : Draft b₂.raw b₂.orders b₂.lit b₂.cold emb B B.axis γ base
      b₂.upper b₂.tape Δ x₀ D ρ π₁)
    (s : Slice.Layout n N₂ H₂ b₀ M₀ b₂.upper d₁₀ md b₂.lit)
    (g : Bands.Compact n b₂.lit b₂.upper)
    (dark : ∀ g, ∃ i ∈ B.area g, b₂.lit i.val = true) :
    Watched n b₂.upper b₂.lit (0,fun _ => 0) b₂.watch N₂ H₂ b₀ M₀ := by
  refine ⟨v.width.symm,by have a := s.space;have := s.large;nlinarith,g,v.mapped,limited s.depth (by have := s.large; have := s.space;nlinarith),?_,?_⟩
  · intro i k _ _ a
    obtain ⟨t,u,_⟩ := (pinSet_spec ..).mp a
    exact (Nat.not_lt_zero _ u).elim
  intro y₀ k h q
  choose j a c using dark
  have inj : Function.Injective j := by
    intro i l w
    by_contra d
    have p := a i
    rw [w] at p
    exact Set.disjoint_left.mp (B.apart _ _ d) p (a l)
  refine le_trans ?_ (show #(Bands.rows (Bands.colors n b₂.lit) (Old.area n b₂.upper k)) ≤ 2*y₀+2
    from by omega)
  let T := univ.filter fun i : Fin n => i ∈ Old.area n b₂.upper k ∧ ∃ t < b₂.watch.1, b₂.watch.2 t = i.val
  have y (i : ↥T) := each_watch v.files i (mem_filter.mp i.property).2.2
  choose f e using y
  change #T ≤ _
  rw [← card_attach]
  apply card_le_card_of_injOn (fun i => j (f i))
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _,?_,c _⟩
    have w := v.site (i:=B.axis (f i)) (j:=j (f i)) (g₁:=f i) h (B.mem _) (a _)
    rw [v.top h,v.top h,e i] at w
    exact w.symm.trans (mem_filter.mp i.property).2.1
  intro i _ l _ r
  exact Subtype.ext ((e i).symm.trans ((congrArg _ (inj r)).trans (e l)))

theorem dormant_watched (v : Draft b₂.raw b₂.orders b₂.lit b₂.cold emb B B.axis γ base
      b₂.upper b₂.tape Δ x₀ D ρ π₁)
    (z : b₂.width = n)
    (s : Slice.Layout n N₂ H₂ b₀ M₀ b₂.tape d₁₀ md b₂.cold)
    (g : Bands.Compact n b₂.cold b₂.tape)
    (d : ∀ i : Fin n, b₂.mask i.val = true → b₂.cold i.val = true ∨ r₁ i.val = true)
    (r : ∀ k < b₂.tape.1, #(Bands.rows (Bands.colors n r₁) (Old.area n b₂.tape k)) ≤
      #(Bands.rows (Bands.colors n b₂.cold) (Old.area n b₂.tape k))+2) :
    Watched n b₂.tape b₂.cold b₂.orders.plan.ends b₂.requests N₂ H₂ b₀ M₀ := by
  refine ⟨z,by have a := s.space;have := s.large;nlinarith,g,v.inside.low,limited s.depth (by have := s.large; have := s.space;nlinarith),?_,?_⟩
  · intro i k _ h a l _ u r
    obtain ⟨i₀,rfl⟩ := pinned v.files a
    obtain ⟨l₀,rfl⟩ := pinned v.files r
    by_cases y : i₀ = l₀
    · rw [y]
    exact (Set.disjoint_left.mp (B.apart _ _ y) ((v.tail _ i).mp h) ((v.tail _ i).mp u)).elim
  intro y₀ k h u
  exact ever (fun i _ w => d _ (each_request v.width.symm v.link _ w)) u
    ((r _ h).trans (Nat.add_le_add_right u _))

theorem rowset (b : Mem Bool) : #(Bands.rowSet n b) ≤ NR15.Compact.Size b n := by
  apply card_le_card_of_injOn Fin.val
  · exact fun i h => mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp h).2⟩
  exact fun i _ j _ e => Fin.ext e

theorem limits (v : Draft b₂.raw b₂.orders b₂.lit b₂.cold emb B B.axis γ base
      b₂.upper b₂.tape Δ x₀ D ρ π₁)
    (z : b₂.width = n)
    (w : Slice.Layout n N₂ H₂ b₀ M₀ b₂.upper d₁₀ md b₂.lit)
    {d₂ : Postorder.Split.Table} {me : Mem ℕ}
    (s : Slice.Layout n N₂ H₂ b₀ M₀ b₂.tape d₂ me b₂.cold)
    (f : Bands.Compact n b₂.lit b₂.upper) (g : Bands.Compact n b₂.cold b₂.tape)
    (dark : ∀ g, ∃ i ∈ B.area g, b₂.lit i.val = true)
    (d : ∀ i : Fin n, b₂.mask i.val = true → b₂.cold i.val = true ∨ r₁ i.val = true)
    (r : ∀ k < b₂.tape.1, #(Bands.rows (Bands.colors n r₁) (Old.area n b₂.tape k)) ≤
      #(Bands.rows (Bands.colors n b₂.cold) (Old.area n b₂.tape k))+2)
    (q : 2*b₂.cut.1 + b₂.active.1 ≤ 16*(H₂*H₂)) : Margins b₂.raw N₂ H₂ M₀ := by
  have u := w.space
  have t := w.large
  exact margins v.inside (active_watched v w f dark) (dormant_watched v z s g d r)
    rfl rfl (by omega) w.bottom (by omega) v.width.symm (by omega)
    ((rowset _).trans (by have := w.few;omega)) ((rowset _).trans (by have := s.few;omega))
    (w.slots.trans (by omega)) (s.slots.trans (by omega))
    (by change 0+b₂.cut.1+b₂.cut.1+b₂.active.1 ≤ _;omega)

end NR15.Root.Rank
