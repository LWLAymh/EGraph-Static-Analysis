# Upstream projects

The analysis was developed against the [software analysis course distribution](https://github.com/Flying2019/sa-lab-handout) at commit [701310f](https://github.com/Flying2019/sa-lab-handout/tree/701310fe946ce4816132a924f26eed3f10f8fa52). This is an independent project. It uses the course's Lab A interface, benchmark markers, test preparation and scoring conventions.

## What the build does

1. Export the pinned `handout/` tree from the supplied local Git repository, or fetch that commit from GitHub when no local source is supplied.
2. In the ignored `build/handout/` copy, switch the `CourseAnalysis` entry point from `TrivialSolver` to `MySolver` and copy the Java analyzer, shared expression parser, loop verifier and function contract verifier.
3. Run the distribution's Gradle wrapper and its `fatJar` task. The comparison tool imports the course scripts from that same copy.

The first successful export is reused. To change the framework revision, review the entry point, JAR name and script interfaces before updating `REVISION` in [build.py](../tools/build.py). Move the generated `build/handout` directory aside before rebuilding. Only use trusted Git sources and build dependencies.

## Attribution

- [Tai-e](https://github.com/pascal-lab/Tai-e) supplies the IR and analysis entry point. The course distribution includes [COPYING](https://github.com/Flying2019/sa-lab-handout/blob/701310fe946ce4816132a924f26eed3f10f8fa52/handout/Tai-e/COPYING) and [COPYING.LESSER](https://github.com/Flying2019/sa-lab-handout/blob/701310fe946ce4816132a924f26eed3f10f8fa52/handout/Tai-e/COPYING.LESSER).
- Max Willsey et al. (POPL 2021), [*egg: Fast and Extensible Equality Saturation*](https://doi.org/10.1145/3434304), especially sections 3 and 4. The [egg source](https://github.com/egraphs-good/egg/blob/main/src/egraph.rs) informed the design of rebuilding and e-class analysis.
- The bounded polynomial representation, Java integration and [focused experiments](../experiments) live in this repository. The public suite and the scorer come from the pinned course checkout.

The project does not redistribute the course distribution or change its terms. No license for upstream materials is granted here.
