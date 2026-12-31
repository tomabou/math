import Rank2.Family.Count

/-! Certificates for disjoint batches. The payment test is quantified
over an arbitrary future book honoring the requested restrictions. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

structure Jobs (m : ℕ) where
  used : Area m
  skip : Finset (Line m)
  requests : List (Wish m)

def Hears (B : Mid m K) (D : Matrix T J K) (w : Wish m) (l' : Log m K) :=
  ∀ v, l'.flat.In v → Clip B D w.area v

def Due (k : ℕ) (u : Cover m) (w : Wish m) :=
  w.extra.card ≤ packet k ∧ (w.origin = seed m ∨ ∃ e o, u.recs e = some o ∧ w.origin = o.origin)

def Jobs.nil (m : ℕ) : Jobs m := ⟨∅,∅,[]⟩
def Jobs.add (f f' : Jobs m) : Jobs m :=
  ⟨f.used ∪ f'.used,f.skip ∪ f'.skip,f'.requests ++ f.requests⟩

open Finset
open scoped Classical
variable {s : Shelf m k} {f f' : Jobs m}

def Jobs.Valid (k : ℕ) (B : Mid m K) (D : Matrix T J K) (l : Log m K) (f : Jobs m) :=
  (∀ w ∈ f.requests, Due k l.page w) ∧
  f.skip ⊆ l.page.active ∧
  f.skip.card ≤ f.requests.length ∧ f.used.card ≤ 2*f.requests.length ∧
  f.requests.length ≤ f.used.card ∧
  ∀ (l' : Log m K), Dropped l l' → l'.flat.Valid →
    (∀ w ∈ f.requests, Hears B D w l') →
    f.requests.length ≤ (f.used ∩ losses l l').card + (f.skip \ l'.page.active).card

theorem Jobs.nil_ok (k : ℕ) (B : Mid m K) (D : Matrix T J K) (l : Log m K) :
    (Jobs.nil m).Valid k B D l := by simp [Valid,nil]

theorem Jobs.Valid.add (hf : f.Valid k B D l) (hf' : f'.Valid k B D l)
    (hd : Disjoint f.used f'.used) (hs : Disjoint f.skip f'.skip) :
    (f.add f').Valid k B D l := by
  obtain ⟨ha,hb,hc,hu,hl,hf⟩ := hf
  obtain ⟨ha',hb',hc',hu',hl',hf'⟩ := hf'
  simp only [Valid,Jobs.add,List.mem_append,List.length_append,card_union_of_disjoint hd,
    card_union_of_disjoint hs]
  refine ⟨fun _ he => he.elim (ha' _) (ha _),union_subset hb hb',by omega,by omega,by omega,?_⟩
  intro l' hg hp hh
  have h₁ := hf _ hg hp (fun _ hw => hh _ (Or.inr hw))
  have h₂ := hf' _ hg hp (fun _ hw => hh _ (Or.inl hw))
  rw [union_inter_distrib_right,union_sdiff_distrib,
    card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left),
    card_union_of_disjoint (hs.mono sdiff_subset sdiff_subset)]
  omega

theorem Jobs.Valid.size (hf : f.Valid k B D l) : f.requests.length ≤ m := by
  exact hf.2.2.2.2.1.trans (by simpa using f.used.card_le_univ)

theorem Jobs.Valid.legal {D₂ : Forest.EntryTable m 2 K} (hf : f.Valid k B D₂ l)
    (hl : Ledger g h B D₂ s n l) : ∀ w ∈ f.requests, w.Legal s n := by
  intro w hw
  obtain ⟨hp,ha⟩ := hf.1 w hw
  refine ⟨?_,hp⟩
  rcases ha with he|⟨e,o,he,ht⟩
  · rw [he];exact hl.root.mono (Nat.zero_le _)
  · rw [ht];exact hl.well _ _ he

def reserve (l : Log m K) := 3*l.left + l.page.active.card

theorem Clean.reserve_le (hl : Clean g h B D l) : reserve l ≤ 6*m := by
  have := hl.stored_count
  have := card_le_card l.page.active_stored
  unfold reserve
  omega

theorem Jobs.Valid.balance (hf : f.Valid k B D l) (hl : Clean g h B D l)
    (hl' : Clean g h' B D l') (hd : Dropped l l') (hh : ∀ w ∈ f.requests, Hears B D w l') :
    f.requests.length + reserve l' ≤ reserve l := by
  have hr := hf.2.2.2.2.2 _ hd hl'.valid hh
  have h₀ := hr.trans (Nat.add_le_add
    ((card_le_card inter_subset_right).trans (hl.loss hl' hd))
    (card_le_card (sdiff_subset_sdiff hf.2.1 (Subset.refl l'.page.active))))
  have h₁ := card_le_card (hl.created hl' hd)
  have h₂ := hl.added hl' hd
  have h₃ := card_sdiff_add_card_inter l.page.active l'.page.active
  have h₄ := card_sdiff_add_card_inter l'.page.active l.page.active
  rw [inter_comm] at h₄
  unfold reserve
  omega

end Rank2.Local
