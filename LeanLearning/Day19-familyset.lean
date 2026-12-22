import Mathlib

/-!
# Day 19: Family Union
-/

example (F : Set (Set U)) : (⋃₀ F)ᶜ = ⋂₀ {s | sᶜ ∈ F}  := by
  apply Set.Subset.antisymm
  -- first direction: (⋃₀ F)ᶜ ⊆ ⋂₀ {s | sᶜ ∈ F}
  · intro x hxfc
    intro t htfc
    rewrite [Set.mem_compl_iff] at hxfc
    -- have htnotf : tᶜ ∈ F := rfl
    -- have xnotintc : x ∉ tᶜ := hxfc tᶜ
    have xnotintc : x ∉ tᶜ := by
      intro h
      exact hxfc ⟨tᶜ, htfc, h⟩   -- witness tᶜ, it's in F, and x ∈ tᶜ
    by_contra hxt
    exact xnotintc hxt          -- hxt : x ∉ t,  goal: False
  -- second direction: ⋂₀ {s | sᶜ ∈ F} ⊆ (⋃₀ F)ᶜ
  · intro x hx                  -- hx : x ∈ ⋂₀ {s | sᶜ ∈ F}
    rewrite [Set.mem_compl_iff] -- goal: x ∉ ⋃₀ F
    intro hxu                   -- hxu : x ∈ ⋃₀ F, goal: False
    obtain ⟨s, hsF, hxs⟩ := hxu -- s ∈ F, x ∈ s
    have hscc : sᶜᶜ ∈ F := by
      rewrite [compl_compl]       -- goal: s ∈ F
      exact hsF
    have hxsc : x ∈ sᶜ := hx sᶜ hscc  -- sᶜ ∈ {u | uᶜ ∈ F} is by definition sᶜᶜ ∈ F
    exact hxsc hxs              -- x ∈ sᶜ means x ∉ s


example (F : Set (Set U)) : (⋂₀ F)ᶜ = ⋃₀ {s | sᶜ ∈ F}  := by
  apply Set.Subset.antisymm
  -- first direction: (⋂₀ F)ᶜ ⊆ ⋃₀ {s | sᶜ ∈ F}
  · intro x hxfc
    rewrite [Set.mem_compl_iff] at hxfc
    rewrite [Set.mem_sInter] at hxfc
    push_neg at hxfc                  -- hxfc : ∃ t ∈ F, x ∉ t
    obtain ⟨t, htF, hxnt⟩ := hxfc     -- t ∈ F, x ∉ t
    have htcc : tᶜᶜ ∈ F := by         -- tᶜ ∈ {s | sᶜ ∈ F} is by definition tᶜᶜ ∈ F
      rewrite [compl_compl]           -- goal: t ∈ F
      exact htF
    exact ⟨tᶜ, htcc, hxnt⟩            -- witness tᶜ; x ∈ tᶜ is by definition x ∉ t
  -- second direction: ⋃₀ {s | sᶜ ∈ F} ⊆ (⋂₀ F)ᶜ
  · intro x hxU                       -- hxU : x ∈ ⋃₀ {s | sᶜ ∈ F}
    rewrite [Set.mem_compl_iff]       -- goal: x ∉ ⋂₀ F
    intro hxI                         -- hxI : x ∈ ⋂₀ F, goal: False
    obtain ⟨t, ht, hxt⟩ := hxU        -- t ∈ {s | sᶜ ∈ F}, x ∈ t
    have htcF : tᶜ ∈ F := ht          -- set-builder membership is by definition tᶜ ∈ F
    have hxtc : x ∈ tᶜ := hxI tᶜ htcF -- x is in every member of F, including tᶜ
    exact hxtc hxt                    -- x ∈ tᶜ means x ∉ t, contradiction with x ∈ t

example (F G : Set (Set U)) (h1 : ∀ s ∈ F, ∃ t ∈ G, s ⊆ t) (h2 : ∃ s ∈ F, ∀ t ∈ G, t ⊆ s) :
    ∃ u, u ∈ F ∩ G := by
  obtain ⟨s, hsF, hGs⟩ := h2              -- s ∈ F, and every member of G is ⊆ s
  obtain ⟨t, htG, hst⟩ := h1 s hsF        -- some t ∈ G with s ⊆ t
  have hts : t ⊆ s := hGs t htG           -- t ∈ G, so t ⊆ s
  have hseq : s = t := Set.Subset.antisymm hst hts
  rewrite [hseq] at hsF                   -- hsF : t ∈ F
  exact ⟨t, hsF, htG⟩                     -- t ∈ F ∩ G


example (F G H : Set (Set U)) (h1 : ∀ s ∈ F, ∃ u ∈ G, s ∩ u ∈ H) : (⋃₀ F) ∩ (⋂₀ G) ⊆ ⋃₀ H := by
  intro x ⟨hxf, hxg⟩
  obtain ⟨s, hsf, hxs⟩ := hxf
  obtain ⟨u, ⟨huG, hsuH⟩⟩ := h1 s hsf
  have hxu := hxg u huG
  exact ⟨s∩u, hsuH, ⟨hxs, hxu⟩⟩

-- Same proof, but with explicit Exists.intro / And.intro instead of ⟨...⟩
example (F G H : Set (Set U)) (h1 : ∀ s ∈ F, ∃ u ∈ G, s ∩ u ∈ H) : (⋃₀ F) ∩ (⋂₀ G) ⊆ ⋃₀ H := by
  intro x ⟨hxf, hxg⟩
  obtain ⟨s, hsf, hxs⟩ := hxf
  obtain ⟨u, ⟨huG, hsuH⟩⟩ := h1 s hsf
  have hxu := hxg u huG
  show ∃ t ∈ H, x ∈ t                      -- unfold x ∈ ⋃₀ H
  apply Exists.intro (s ∩ u)               -- pick t := s ∩ u
  exact And.intro hsuH (And.intro hxs hxu) -- s ∩ u ∈ H ∧ (x ∈ s ∧ x ∈ u)
