import NR53.WideLabTrialSeek
import NR53.WideLabHandWitness

/-! Every mask hitting a specified root is between the start of its child tape and its own final entry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
variable {κ : Archive F (Fin n)} {o : ℕ}

theorem Journal.tiles (v : Journal root a π p s L P A u b₀ b₁) (w : Prefix b₁ b₂) :
    (Branched.orderTag n b₂).Span b₀.1 b₁.1 L := by
  obtain ⟨_,α,_,_,x,rfl,_,_,k,_,_⟩ := v
  rw [← x]
  exact (k _ w).taped.span

def Limits (κ : Archive F (Fin n)) (o t : ℕ) (L : Set (Fin n)) :=
  ∀ k, k < κ.count → ∀ i ∈ L, κ.zone k i → o ≤ k ∧ k ≤ t

def Block (z : Layer F) (a : Fin n → Fin n) (p : Fin n → ℤ)
    (h : Fin n → Pile F) (j : Fin n) (ω : Replace.Packet F) :=
  ∃ S, ∃ (e : ℕ) (b₀ : Replace.Packet F), Covers z a p h S ∧ j ∈ S ∧ pivot z = j.val ∧
    Roll.depth (kids z) < e ∧
    Prefix (push z (walk e (kids z) b₀).1) ω ∧
    Earlier (Branched.orderTag n ω) b₀.1 (part a j) ∧
    Limits (Branched.orderTag n ω) b₀.1 (walk e (kids z) b₀).1.1 (part a j)

/-! Walk only as far as the chosen root while retaining masks of all preceding and following records. -/
set_option maxHeartbeats 1200000 in
theorem seek_block (m : Binary root) (o : ∀ i, s i % 2 = 1)
    (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (w : ∀ j ∈ S, Tree A root h j (part a j) u)
    (q : ∀ j ∈ S, Past h π p j (part a j)) (l : Roll.depth z < e)
    (before : Earlier (Branched.orderTag n b₂) b₀.1 (a ⁻¹' S))
    (step₀ : Prefix (walk e z b₀).1 b₂)
    (finish : (walk e z b₀).1.1 = b₂.1)
    (free : ∀ k, k < b₀.1 → ∀ i ∈ part a j, ¬(Branched.orderTag n b₂).zone k i)
    (y₀ : j ∈ S) (self : a j = j) (n₀ : 0 < (h j).2.1) :
    ∃ z₀, Block z₀ a p h j b₂ := by
  induction e generalizing z S b₀ with
  | zero => omega
  | succ e ih =>
    have t : ¬∀ i, a i ∈ S → (h i).2.1 = 0 :=
      fun v => n₀.ne' (v j (self.symm ▸ y₀))
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set k := a i
    have t₁ := (g k v).real o
    have t₂ := w k v
    have t₃ := q k v
    cases g k v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t x _ h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have u₀ : AtHead z a p h S k d t := ⟨f,v,x,h₀,l₀,r₀,c⟩
      obtain ⟨w',v'⟩ := t₂.opened c a₀
      rw [step b] at step₀ finish
      have r := records (e:=e) (b₀:=push z (walk e (kids z) b₀).1) m o u₀.rest
        (fun _ h => g _ h.1) (fun _ h => w _ h.1) (fun _ h => q _ h.1) (by omega)
      have tail₀ := r.1.1.trans step₀
      by_cases eq : j = k
      · subst j
        refine ⟨z,S,e,b₀,f,v,h₀,by omega,tail₀,before.shrink (fun _ x => u₀.here x),?_⟩
        intro q m i h g
        refine ⟨le_of_not_gt (fun e => free _ e _ h g),?_⟩
        by_contra! low
        have after := r.1.tiles step₀
        rw [finish] at after
        exact (after.inside q low m i g).2 h
      obtain ⟨f₁,_⟩ := records (b₀:=b₀) m o (u₀.inner a₀) j₀ v'.trees
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) (by omega : Roll.depth (kids z) < e)
      rw [cells a₀] at f₁
      have r₁ := assemble (a:=a) (z:=z) o h₁ r₀ x v' a₀ (z₀ _ h₁) f₁
        (fun _ v => v) (fun _ h _ => u₀.entry h)
      refine ih u₀.rest (fun _ h => g _ h.1) (fun _ h => w _ h.1)
        (fun _ h => q _ h.1) (by omega) ?_ step₀ finish ?_ ⟨y₀,eq⟩
      · exact (before.shrink (fun i m => Or.elim m (fun q => u₀.here q) (fun q => q.1))).next
          r₁ tail₀ (Set.disjoint_left.mpr (fun i s t => t.2 s))
      intro q h₀ i h v
      by_cases m : q < b₀.1
      · exact free q m i h v
      have b : i ∈ part a k := (r₁.tiles tail₀).inside q (le_of_not_gt m) h₀ i v
      exact eq ((show a i = j from h).symm.trans b)

/-! The local record keeps both endpoints of the contiguous lower block. -/
def Lined (κ : Archive F (Fin n)) (root : Fin n → Fin n) (π s : Fin n → ℤ)
    (j : Fin n) (d : Plate F n) (L : Set (Fin n))
    (A : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F) (t : ℕ) :=
  ∃ o, ∃ α : Spin.Structure (Fin n), ∃ Q, ∃ U : Op,
    α.zone = L ∧ respects root α ∧
    Kept (Probe κ π s A) false o α π d.price s Q U ∧
    Parallel Q (Join d.parts (centers d.pin L)) ∧
    Samples L U u (blocked d.pin A) ∧
    Limits κ o (o+α.nodes) L ∧
    ∀ E, κ.Known (o+α.nodes) L π d.price s t j (vector j d L) E

theorem journal_lined
    (e : Limits (Branched.orderTag n b₂) b₀.1 b₁.1 L) (v : Earlier (Branched.orderTag n b₂) b₀.1 L)
    (r : Journal root d.pin π d.price s L (Join d.parts (centers d.pin L))
      (blocked d.pin A) u b₀ b₁) (w : Prefix b₁ b₂)
    (y : ∀ E, (Branched.orderTag n b₂).Known b₁.1 L π d.price s t j (vector j d L) E) :
    Lined (Branched.orderTag n b₂) root π s j d L A u t := by
  obtain ⟨_,α,Q,U,x,rfl,z,l,k,b,f⟩ := r
  obtain ⟨M,Y,p,c,h,g⟩ := v
  have a := k _ w
  have d₀ : FitsInside α U A := by
    intro i j t
    have h := Structure.member t
    have r := Deferred.Ledger.sampled_second a.clean.built.confined f i h.1 j h.2
    simp only [blocked,Matrix.of_apply,ite_eq_left (l i j t)] at r
    exact r
  exact ⟨_,α,Q,U,rfl,z,(a.observe (fun _ _ => ⟨rfl,rfl⟩) d₀ p c h g).1,b,f,x.symm ▸ e,x.symm ▸ y⟩

theorem Block.child
    (f : Block z a p h j b₂) (f₀ : part a j = L)
    (m : Binary root) (o : ∀ i, s i % 2 = 1)
    (l : j ∈ L) (len : ∀ i ∈ L, (h i).1 = t)
    (cost : ∀ i ∈ L, p i = Wedge.stretch d.price j t i)
    (c : d.Points h L) (g : d.Inside s j L P)
    (x : ∀ i ∈ centers d.pin L, Shelf s d.price d.old i (d.cell i) (d.parts i))
    (w : Children A root j L d u v)
    (q : ∀ i ∈ centers d.pin L, Past d.old π d.price i (d.cell i)) :
    Lined (Branched.orderTag n b₂) root π s j d L A v t := by
  subst L
  obtain ⟨S,e,b₀,f,y,k,z₀,w₀,r,i₀⟩ := f
  have v₀ : AtHead z a p h S j d t := ⟨f,y,l,k,len,cost,c⟩
  have c₀ := (records (b₀:=b₀) m o (v₀.inner g) x w.trees q z₀).1
  rw [cells g] at c₀
  exact journal_lined i₀ r c₀ ((Prefix.append _ _).trans w₀) (fun _ => v₀.entry w₀)

end NR53.Phys.Reader.Collect
