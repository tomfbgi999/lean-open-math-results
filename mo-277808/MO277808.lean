import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MO277808

open SimpleGraph

/-- A perfect elimination ordering witnesses that a finite graph is chordal. -/
def Chordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j k, i < j → i < k → j ≠ k →
    G.Adj (e i) (e j) → G.Adj (e i) (e k) → G.Adj (e j) (e k)

noncomputable def goodCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v =>
    (G.neighborSet v).ncard ≤ k * (G.induce (G.neighborSet v)).cliqueNum).card

def HasUniformProportion (k : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Chordal G →
      ε * (n : ℝ) ≤ (goodCount G k : ℝ)

/-- The first 3w vertices are the auxiliary vertices.
The next w² vertices are a path to the (w−1)st power. -/
def order (w : ℕ) : ℕ := 3*w + w*w

def blockStart (w x : ℕ) : ℕ := 3*w + (x/3)*w

def orderedEdge (w x y : ℕ) : Prop :=
  x < y ∧
    if x < 3*w then blockStart w x ≤ y ∧ y < blockStart w x + w
    else y < x+w

def exampleGraph (w : ℕ) : SimpleGraph (Fin (order w)) where
  Adj x y := orderedEdge w x.val y.val ∨ orderedEdge w y.val x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;> exact (Nat.lt_irrefl x.val h.1).elim⟩

private theorem adj_of_lt {w : ℕ} {x y : Fin (order w)} (hlt : x < y) :
    (exampleGraph w).Adj x y ↔ orderedEdge w x.val y.val := by
  change orderedEdge w x.val y.val ∨ orderedEdge w y.val x.val ↔ _
  have hne : ¬ orderedEdge w y.val x.val := fun h => (not_lt_of_ge hlt.le) h.1
  simp [hne]

theorem example_chordal (w : ℕ) : Chordal (exampleGraph w) := by
  refine ⟨Equiv.refl _, ?_⟩
  intro x y z hxy hxz hyz h₁ h₂
  change (exampleGraph w).Adj x y at h₁
  change (exampleGraph w).Adj x z at h₂
  change (exampleGraph w).Adj y z
  have hy := (adj_of_lt hxy).mp h₁
  have hz := (adj_of_lt hxz).mp h₂
  have hcore : 3*w ≤ y.val ∧ 3*w ≤ z.val := by
    by_cases hx : x.val < 3*w
    · have hy' := hy.2
      have hz' := hz.2
      rw [if_pos hx] at hy' hz'
      unfold blockStart at hy' hz'
      omega
    · omega
  have hw (a b : Fin (order w)) (ha : 3*w ≤ a.val) (hab : a < b)
      (hgap : b.val < a.val+w) : (exampleGraph w).Adj a b :=
    (adj_of_lt hab).mpr ⟨hab, by simp [Nat.not_lt_of_ge ha, hgap]⟩
  have hgap : y.val < z.val+w ∧ z.val < y.val+w := by
    by_cases hx : x.val < 3*w
    · have hy' := hy.2
      have hz' := hz.2
      rw [if_pos hx] at hy' hz'
      omega
    · have hy' := hy.2
      have hz' := hz.2
      rw [if_neg hx] at hy' hz'
      omega
  rcases lt_or_gt_of_ne hyz with h | h
  · exact hw y z hcore.1 h hgap.2
  · exact (hw z y hcore.2 h hgap.1).symm

private def Later {w : ℕ} (x : Fin (order w)) :=
  {y : Fin (order w) // x < y ∧ (exampleGraph w).Adj x y}

private theorem later_injective {w : ℕ} (x : Fin (order w)) :
    ∃ f : Later x → Fin w, Function.Injective f := by
  by_cases hx : x.val < 3*w
  · let f : Later x → Fin w := fun y => ⟨y.val.val - blockStart w x.val, by
      have ha := ((adj_of_lt y.property.1).mp y.property.2).2
      rw [if_pos hx] at ha
      omega⟩
    refine ⟨f, ?_⟩
    intro y z h
    have hy := ((adj_of_lt y.property.1).mp y.property.2).2
    have hz := ((adj_of_lt z.property.1).mp z.property.2).2
    rw [if_pos hx] at hy hz
    have he := congrArg Fin.val h
    change y.val.val - blockStart w x.val = z.val.val - blockStart w x.val at he
    exact Subtype.ext (Fin.ext (by omega))
  · let f : Later x → Fin w := fun y => ⟨y.val.val - x.val - 1, by
      have ha := ((adj_of_lt y.property.1).mp y.property.2)
      have ha' := ha.2
      have hxy := ha.1
      rw [if_neg hx] at ha'
      omega⟩
    refine ⟨f, ?_⟩
    intro y z h
    have hy : x.val < y.val.val := y.property.1
    have hz : x.val < z.val.val := z.property.1
    have he := congrArg Fin.val h
    change y.val.val - x.val - 1 = z.val.val - x.val - 1 at he
    exact Subtype.ext (Fin.ext (by omega))

theorem clique_bound {w : ℕ} {s : Finset (Fin (order w))}
    (hs : (exampleGraph w).IsClique s) : s.card ≤ w+1 := by
  classical
  by_cases h : s.Nonempty
  · let x := s.min' h
    have hx : x ∈ s := s.min'_mem h
    obtain ⟨f, hf⟩ := later_injective x
    let T := s.erase x
    let g : T → Later x := fun y => ⟨y.val, by
      obtain ⟨hyne,hys⟩ := Finset.mem_erase.mp y.property
      have hxy := lt_of_le_of_ne (s.min'_le _ hys) (Ne.symm hyne)
      exact ⟨hxy,hs hx hys hxy.ne⟩⟩
    have hcard := Fintype.card_le_of_injective (f ∘ g) (hf.comp (by
      intro i j hij
      have hv := congrArg (fun y : Later x => y.val) hij
      exact Subtype.ext hv))
    have hcard' : (s.erase x).card ≤ w := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using hcard
    rw [Finset.card_erase_of_mem hx] at hcard'
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

theorem local_clique_bound (w : ℕ) (x : Fin (order w)) :
    ((exampleGraph w).induce ((exampleGraph w).neighborSet x)).cliqueNum ≤ w := by
  classical
  let G := exampleGraph w
  let H := G.induce (G.neighborSet x)
  obtain ⟨s,hs⟩ := H.exists_isNClique_cliqueNum
  let e : G.neighborSet x ↪ Fin (order w) := ⟨Subtype.val,Subtype.val_injective⟩
  let t := s.map e
  have hxt : x ∉ t := by
    intro h
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp h
    have hadj : G.Adj x v.val := v.property
    change v.val = x at hv
    rw [hv] at hadj
    exact G.loopless.irrefl x hadj
  have hclique : G.IsClique ((insert x t : Finset (Fin (order w))) : Set _) := by
    rw [Finset.coe_insert, isClique_insert]
    constructor
    · intro a ha b hb hab
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hb
      exact hs.isClique hu hv (fun h => hab (congrArg e h))
    · intro y hy _
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
      exact v.property
  have hcard := clique_bound (w := w) (s := insert x t) hclique
  rw [Finset.card_insert_of_notMem hxt, Finset.card_map, hs.card_eq] at hcard
  exact Nat.le_of_succ_le_succ hcard

/-- The interior old vertices each have w−1 earlier and w−1 later old
neighbors, as well as their three auxiliary neighbors. -/
theorem interior_degree {w : ℕ} (hw : 0 < w) (x : Fin (order w))
    (hleft : 4*w ≤ x.val) (hright : x.val+w < order w) :
    2*w+1 ≤ ((exampleGraph w).neighborSet x).ncard := by
  classical
  let B := (x.val-3*w)/w
  have hB : B < w := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    have hx := x.isLt
    unfold order at hx
    omega
  have hlow : 3*w + B*w ≤ x.val := by
    have h := Nat.div_mul_le_self (x.val-3*w) w
    change B*w ≤ x.val-3*w at h
    omega
  have hhigh : x.val < 3*w+B*w+w := by
    have hmod := Nat.mod_lt (x.val-3*w) hw
    have hdiv := Nat.mod_add_div (x.val-3*w) w
    rw [Nat.mul_comm w] at hdiv
    change (x.val-3*w)%w + B*w = x.val-3*w at hdiv
    omega
  have aux (i : ℕ) (hi : i < 3) : 3*B+i < 3*w := by omega
  let index (i : Fin (2*w+1)) :=
    if i.val < w-1 then x.val-(w-1)+i.val else
    if i.val < 2*(w-1) then x.val+1+(i.val-(w-1))
    else 3*B+(i.val-2*(w-1))
  have index_lt (i : Fin (2*w+1)) : index i < order w := by
    have hi := i.isLt
    have hx := x.isLt
    have hb := aux 2 (by decide)
    unfold index order at *
    split <;> (try split) <;> omega
  let f : Fin (2*w+1) → (exampleGraph w).neighborSet x := fun i =>
    ⟨⟨index i,index_lt i⟩,by
      let y : Fin (order w) := ⟨index i,index_lt i⟩
      change (exampleGraph w).Adj x y
      by_cases hα : i.val < w-1
      · have hy : y.val = x.val-(w-1)+i.val := if_pos hα
        have hyx : y < x := by
          change y.val < x.val
          omega
        have hycore : 3*w ≤ y.val := by omega
        have hgap : x.val < y.val+w := by omega
        exact ((adj_of_lt hyx).mpr ⟨hyx,by simp [not_lt_of_ge hycore,hgap]⟩).symm
      · by_cases hβ : i.val < 2*(w-1)
        · have hy : y.val = x.val+1+(i.val-(w-1)) := by
            change index i = _
            simp [index,hα,hβ]
          have hxy : x < y := by
            change x.val < y.val
            omega
          exact (adj_of_lt hxy).mpr ⟨hxy,by rw [if_neg (by omega)]; omega⟩
        · let j := i.val-2*(w-1)
          have hj : j < 3 := by
            have hi := i.isLt
            dsimp [j]
            omega
          have hy : y.val = 3*B+j := by
            change index i = _
            simp [index,hα,hβ,j]
          have hyleaf : y.val < 3*w := hy ▸ aux j hj
          have hyx : y < x := by
            change y.val < x.val
            omega
          have hs : blockStart w y.val = 3*w+B*w := by
            rw [blockStart,hy,show (3*B+j)/3 = B by omega]
          exact ((adj_of_lt hyx).mpr ⟨hyx,by rw [if_pos hyleaf,hs]; exact ⟨hlow,hhigh⟩⟩).symm⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hv := congrArg (fun y : (exampleGraph w).neighborSet x => y.val.val) he
    change index i = index j at hv
    unfold index at hv
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    have ha : 3*B+2 < 3*w := aux 2 (by decide)
    split at hv <;> split at hv <;> (try split at hv) <;> (try split at hv) <;> omega
  have hc := Fintype.card_le_of_injective f hinj
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simpa using hc

theorem example_good_bound {w : ℕ} (hw : 0 < w) :
    goodCount (exampleGraph w) 2 ≤ 5*w := by
  classical
  let G := exampleGraph w
  let S := Finset.univ.filter (fun x : Fin (order w) =>
    (G.neighborSet x).ncard ≤ 2*(G.induce (G.neighborSet x)).cliqueNum)
  change S.card ≤ 5*w
  have hboundary (x : S) : x.val.val < 4*w ∨ order w ≤ x.val.val+w := by
    by_contra! h
    have hd := interior_degree hw x.val h.1 h.2
    have hc := local_clique_bound w x.val
    have hg := (Finset.mem_filter.mp x.property).2
    change ((exampleGraph w).neighborSet x.val).ncard ≤
      2*((exampleGraph w).induce ((exampleGraph w).neighborSet x.val)).cliqueNum at hg
    omega
  let label (x : S) :=
    if x.val.val < 4*w then x.val.val else 4*w+(x.val.val-(order w-w))
  let f : S → Fin (5*w) := fun x => ⟨label x,by
    have hx := x.val.isLt
    unfold label
    split <;> omega⟩
  have hinj : Function.Injective f := by
    intro x y he
    have h := congrArg Fin.val he
    have hx := hboundary x
    have hy := hboundary y
    have hx' := x.val.isLt
    have hy' := y.val.isLt
    change label x = label y at h
    unfold label at h
    apply Subtype.ext
    apply Fin.ext
    split at h <;> split at h <;> omega
  simpa using Fintype.card_le_of_injective f hinj

/-- There is no positive universal proportion at k=2, even on this explicit
family of interval graphs. -/
theorem noConstantAtTwo : ¬ HasUniformProportion 2 := by
  rintro ⟨ε,hε,h⟩
  obtain ⟨w,hw⟩ := exists_nat_gt (max (1 : ℝ) (5/ε))
  have hw0 : 0 < w := by
    have h := (le_max_left (1 : ℝ) (5/ε)).trans_lt hw
    exact_mod_cast (show (0 : ℝ) < (w : ℝ) by linarith)
  have hmul : 5 < (w : ℝ)*ε :=
    (div_lt_iff₀ hε).mp ((le_max_right (1 : ℝ) (5/ε)).trans_lt hw)
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw0
  have hn : 5*(w : ℝ) < ε*(order w : ℝ) := by
    have hbig := mul_lt_mul_of_pos_right hmul hwR
    dsimp [order]
    push_cast
    nlinarith [mul_nonneg hε.le hwR.le]
  have hg : (goodCount (exampleGraph w) 2 : ℝ) ≤ 5*(w : ℝ) := by
    exact_mod_cast example_good_bound hw0
  exact hn.not_ge ((h (order w) (exampleGraph w) (example_chordal w)).trans hg)

/-- Refutes the original universal statement using the nondegenerate k=2. -/
theorem disproof : ¬ ∀ k : ℕ, HasUniformProportion k :=
  fun h => noConstantAtTwo (h 2)

/-- Refutes the strengthened reading in which the quantifier starts at k=2. -/
theorem disproof_from_two : ¬ ∀ k : ℕ, 2 ≤ k → HasUniformProportion k :=
  fun h => noConstantAtTwo (h 2 le_rfl)

#print axioms example_chordal
#print axioms local_clique_bound
#print axioms interior_degree
#print axioms example_good_bound
#print axioms noConstantAtTwo
#print axioms disproof
#print axioms disproof_from_two

end MO277808
