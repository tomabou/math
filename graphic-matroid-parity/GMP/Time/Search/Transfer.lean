import GMP.Time.Search.Family

/-!
# Sets absorbed by a block registration

No old cut is ever split. An old cut either sits entirely below the
new region or stays in an unchanged block. The new region contains
at least one old pending name outside every old cut.
-/

namespace GMP.Search.Cuts

open GMP.Graphic UMP.HI Names Ordered.Input Change

structure Transfer {V : Type} (t w : State V Bit) (b : V) (xs : List V) : Prop where
  nonempty : 0 < xs.length
  diff : b ∉ xs
  names : ∀ z ∈ b::xs, t.block z = z
  into : ∀ z, w.block z = b ↔ t.block z ∈ b::xs
  outside : ∀ z, t.block z ∉ b::xs → w.block z = t.block z

namespace Transfer

variable {V : Type} {t w : State V Bit} {x y b z : V} {xs : List V}

theorem actual {n m k : ℕ} {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
    {x y b : Node n m} {t w : State (Node n m) Bit} {d : Change.Plan}
    {xs : List (Node n m)} {live : Node n m → Bool}
    (a : Action A s t k x y w d xs live)
    (ok : valid A s t) (l : Lump t w d xs b) : Transfer t w b xs where
  nonempty := a.positive
  diff := l.extra
  names := l.names ok.2.2.1.tracked.names (a.roster ok)
  into z := (l.into z).trans List.mem_cons.symm
  outside z h := by rw [l.block,ite_eq_right (List.mem_cons.not.mp h)]

variable (u : Transfer t w b xs)
include u

theorem seed : t.block b = b := u.names b List.mem_cons_self

theorem at_seed : w.block b = b :=
  (u.into b).mpr (by rw [u.seed]; exact List.mem_cons_self)

theorem survives (old : t.block x = x) (no : x ∉ b::xs) : w.block x = x :=
  (u.outside x (old.symm ▸ no)).trans old

theorem away (hx : w.block x = x) (ne : x ≠ b) :
    t.block x = x ∧ x ∉ b::xs := by
  have out : t.block x ∉ b::xs := (u.into x).not.mp (by rw [hx]; exact ne)
  have fixed := (u.outside _ out).symm.trans hx
  exact ⟨fixed,fixed ▸ out⟩

theorem hold (eq : t.block x = t.block y) : w.block x = w.block y := by
  by_cases h : t.block x ∈ b::xs
  · exact ((u.into x).mpr h).trans ((u.into y).mpr (eq ▸ h)).symm
  rw [u.outside _ h,u.outside y (eq ▸ h),eq]

variable [Fintype V] [DecidableEq V]

theorem contains (hz : z ∈ xs) : z ∈ region w b := by
  have mem := List.mem_cons_of_mem b hz
  exact mem_region.mpr ⟨(u.into z).mpr (by rw [u.names _ mem]; exact mem),
    fun e => u.diff (e ▸ hz)⟩

theorem preserve (_old : t.block x = x) (no : x ∉ b::xs) :
    region w x = region t x := by
  ext z
  have ne : b ≠ x := fun e => no (List.mem_cons.mpr (.inl e.symm))
  rw [mem_region,mem_region]
  refine and_congr ?_ Iff.rfl
  by_cases mem : t.block z ∈ b::xs
  · rw [(u.into z).mpr mem]
    exact iff_of_false ne (fun e => no (e ▸ mem))
  rw [u.outside _ mem]

theorem absorb (_old : t.block x = x) (inSet : x ∈ b::xs) :
    region t x ⊆ region w b := by
  intro v hv
  obtain ⟨same,ne⟩ := mem_region.mp hv
  refine mem_region.mpr ⟨(u.into v).mpr (same.symm ▸ inSet),?_⟩
  rintro rfl
  exact ne (u.seed.symm.trans same)

theorem shifted (old : t.block x = x) :
    ∃ y, w.block y = y ∧ region t x ⊆ region w y := by
  by_cases inSet : x ∈ b::xs
  · exact ⟨b,u.at_seed,u.absorb old inSet⟩
  exact ⟨x,u.survives old inSet,(u.preserve old inSet).symm.subset⟩

theorem touched (_old : t.block x = x) (inX : z ∈ region t x)
    (inW : z ∈ region w b) : x ∈ b::xs := by
  have eq := (mem_region.mp inX).1
  rw [← eq]
  exact (u.into _).mp (mem_region.mp inW).1

theorem larger {f : Family V} (h : f.Sound t) (i : ℕ) (hi : i < f.size) :
    ¬ region w b ⊆ (f.row i).members := by
  obtain ⟨z,mem⟩ := List.length_pos_iff_exists_mem.mp u.nonempty
  exact fun sub => h.outside (u.names z (List.mem_cons_of_mem _ mem)) _ hi (sub (u.contains mem))

theorem newAt {f : Family V} (h : f.Sound t) (i : ℕ) (hi : i < f.size)
    (inside : z ∈ (f.row i).members) (mem : z ∈ region w b) :
    (f.row i).members ⊆ region w b := by
  obtain ⟨x,old,sub⟩ := h.localAt i hi
  exact sub.trans (u.absorb old (u.touched old (sub inside) mem))

end Transfer
end GMP.Search.Cuts
