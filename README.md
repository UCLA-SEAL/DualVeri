# DualVeri (ICSE 2027)

**Agentic Proof and Property-Based Testing via Property-Templates in Data-Intensive Computing**

Seongmin Lee, Yaoxuan Wu, and Miryung Kim. [Paper on arXiv](https://arxiv.org/abs/2607.09072)

## Quick start

Download the AE image from the [reviewer release](https://github.com/UCLA-SEAL/DualVeri/releases/tag/icse2027-ae) and run the offline checks with Docker.

```bash
docker load -i dualveri-ae-amd64.tar.zst
docker run --rm --network none --hostname localhost dualveri:ae
```

If the download is split into `.part-*` files, load it with `cat dualveri-ae-amd64.tar.zst.part-* | docker load`.

## Artifact contents

- Docker and native setup, API key requirements, and commands for each experiment. [Reproduce experiments](REPRODUCE.md)
- The 400 property cards, corresponding Template tests, and final evaluation outcomes. [Property results](results/properties.csv)
- Lean proof outcomes, review labels, and paths to the 250 generated proofs. [Proof review](results/proof-review.csv)
- Definitions of the four template families and their property inventory. [Template specification](TemplateSpec.pdf)

## Citation

```bibtex
@inproceedings{lee2027dualveri,
  author    = {Lee, Seongmin and Wu, Yaoxuan and Kim, Miryung},
  title     = {Agentic Proof and Property-Based Testing via Property-Templates in Data-Intensive Computing},
  booktitle = {Proceedings of the {IEEE}/{ACM} 49th International Conference on Software Engineering ({ICSE})},
  year      = {2027}
}
```
